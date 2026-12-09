theory Infer
  imports Unify Subject_Reduction
begin

section \<open>The type-inference algorithm infer (Sections 5.2--5.4)\<close>

text \<open>
  Definition 25, Theorem 6, Lemma 9 and Theorems 7--10 of \<^verbatim>\<open>md/5-2-revised.md\<close>,
  \<^verbatim>\<open>md/5-3-revised.md\<close> and \<^verbatim>\<open>md/5-4-revised.md\<close> (notes G31--G40).  Lemma 8 is in theory
  \<open>Syntax_Directed\<close>, and the examples of Section 5.2 are in theory \<open>Infer_Examples\<close>.

  As for unify, the finite set \<open>V\<close> of the type variables already used replaces the set \<open>\<V>\<close> of
  the fresh ones (decision 4 of \<^verbatim>\<open>PLAN.md\<close>), and the algorithm is a nondeterministic relation
  (decision 3): \<open>infer As E M A V r\<close> says that \<open>r\<close> is a possible result of
  \<open>infer({\<alpha>\<^sub>1, \<dots>, \<alpha>\<^sub>n}, E, M, A, V)\<close>, with \<open>As = {\<alpha>\<^sub>1, \<dots>, \<alpha>\<^sub>n}\<close>; \<open>r\<close> is \<open>Some (\<theta>, V')\<close> for an
  output and \<open>None\<close> for failure.  The fresh variables of each case are any variables outside
  \<open>V\<close>, and they are added to it.

  The theory \<open>Unify\<close> brings in the metric spaces of \<open>Real_Vector_Spaces\<close> (through the base
  session), so here \<open>dist\<close> is Definition 21 (theory \<open>Syntax_Directed\<close>) and the metric is
  \<open>dist_class.dist\<close>; the formalization does not use the metric.  The notation \<open>\<turnstile>\<close> of the
  simple typing of the base session, which the base theory \<open>Unification\<close> brings back, is
  removed again, as in theory \<open>ML_Typing\<close>.
\<close>

no_notation typing ("_ \<turnstile> _ : _" [51, 51, 51] 50)

subsection \<open>The outermost-quantified environment type \<open>\<forall>\<alpha>\<^sub>1\<dots>\<forall>\<alpha>\<^sub>n.E\<close>\<close>

text \<open>\<open>sforall_set As E\<close> is \<open>\<forall>\<alpha>\<^sub>1\<dots>\<forall>\<alpha>\<^sub>n.E\<close>: each \<open>\<alpha>\<^sub>i\<close> becomes the index \<open>\<alpha>\<^sub>i\<close>, as in the closure
  (Definition 19).\<close>

definition sforall_set :: "tvar fset \<Rightarrow> envty \<Rightarrow> senv" where
  "sforall_set As E = sclose_map_env (\<lambda>\<alpha>. if \<alpha> |\<in>| As then Some \<alpha> else None) (smono_env E)"

lemma valid_sforall_set [simp]: "valid_senv (sforall_set As E) \<longleftrightarrow> valid_env E"
  by (simp add: sforall_set_def)

lemma Ftv_sforall_set: "Ftv_env (sforall_set As E) = {\<alpha>. Inl \<alpha> \<in> ftv_env E} - fset As"
  by (auto simp: sforall_set_def Ftv_env_smono split: if_splits)

lemma sinst_env_sforall_set: "sinst_env f (sforall_set As E) = esubst (qsubst (fset As) f) E"
proof -
  have "map_subst (\<lambda>\<alpha>. if \<alpha> |\<in>| As then Some \<alpha> else None) f = qsubst (fset As) f"
    by (auto simp: map_subst_def qsubst_def fun_eq_iff)
  then show ?thesis
    by (simp add: sforall_set_def sinst_env_sclose_map_ssubst)
qed

lemma closure_sforall_set: "closure H F = sforall_set (Abs_fset (clos_vars H F)) H"
proof -
  have "(\<lambda>\<alpha>. if \<alpha> |\<in>| Abs_fset (clos_vars H F) then Some \<alpha> else None) = clos_map H F"
    by (auto simp: clos_map_def fun_eq_iff Abs_fset_inverse)
  then show ?thesis by (simp add: closure_def sforall_set_def)
qed

lemma ssubst_sforall_set:
  assumes "\<forall>\<alpha> \<in> fset As. Inl \<alpha> \<notin> svar \<theta>"
  shows "ssubst_env \<theta> (sforall_set As E) = sforall_set As (esubst \<theta> E)"
proof -
  have "ssubst_env \<theta> (sclose_map_env (\<lambda>\<alpha>. if \<alpha> |\<in>| As then Some \<alpha> else None) (smono_env E)) =
      sclose_map_env (\<lambda>\<alpha>. if \<alpha> |\<in>| As then Some \<alpha> else None) (ssubst_env \<theta> (smono_env E))"
    by (rule ssubst_sclose_map(2)) (use assms in \<open>auto split: if_splits\<close>)
  then show ?thesis by (simp add: sforall_set_def)
qed

subsection \<open>The variables of substitutions\<close>

lemma ftv_vimg_svar: "ftv (vimg \<theta> v) \<subseteq> insert v (svar \<theta>)"
proof (cases "v \<in> sdom \<theta>")
  case True
  then show ?thesis using ftv_vimg_subset_svar by blast
next
  case False
  then show ?thesis by (simp add: in_sdom_vimg)
qed

lemma ftv_tsubst_svar: "ftv (tsubst \<theta> A) \<subseteq> ftv A \<union> svar \<theta>"
  and ftv_esubst_svar: "ftv_env (esubst \<theta> E) \<subseteq> ftv_env E \<union> svar \<theta>"
  using ftv_tsubst[of \<theta> A] ftv_esubst[of \<theta> E] ftv_vimg_svar[of \<theta>] by blast+

lemma svar_scomp: "svar (\<theta> \<circ>\<^sub>s \<tau>) \<subseteq> svar \<theta> \<union> svar \<tau>"
proof
  fix w
  assume "w \<in> svar (\<theta> \<circ>\<^sub>s \<tau>)"
  then obtain v where v: "v \<in> sdom (\<theta> \<circ>\<^sub>s \<tau>)" and w: "w = v \<or> w \<in> ftv (vimg (\<theta> \<circ>\<^sub>s \<tau>) v)"
    by (auto simp: svar_def)
  have vd: "v \<in> sdom \<theta> \<or> v \<in> sdom \<tau>" using v sdom_scomp by blast
  show "w \<in> svar \<theta> \<union> svar \<tau>"
  proof (cases "w = v")
    case True
    with vd show ?thesis using sdom_subset_svar by blast
  next
    case False
    with w have wi: "w \<in> ftv (tsubst \<tau> (vimg \<theta> v))" by simp
    show ?thesis
    proof (cases "v \<in> sdom \<theta>")
      case True
      then have "ftv (vimg \<theta> v) \<subseteq> svar \<theta>" by (rule ftv_vimg_subset_svar)
      with wi ftv_tsubst_svar[of \<tau> "vimg \<theta> v"] show ?thesis by blast
    next
      case False
      then have "vimg \<theta> v = var_ty v" by (simp add: in_sdom_vimg)
      with wi have "w \<in> ftv (vimg \<tau> v)" by (cases v) simp_all
      moreover from False vd have "v \<in> sdom \<tau>" by simp
      ultimately show ?thesis using ftv_vimg_subset_svar by blast
    qed
  qed
qed

subsection \<open>Definition 25: the algorithm infer\<close>

text \<open>
  The cases of Definition 25 as revised by notes G31--G33.  In the cases \<open>x\<close> and \<open>id\<close>, the
  quantified \<open>\<alpha>\<^sub>i\<close> are renamed by an injective \<open>h\<close> to fresh \<open>h \<alpha>\<^sub>i\<close>; \<open>E[\<alpha>\<^sub>i := \<alpha>'\<^sub>i]\<close> is
  \<open>esubst (qsubst As (\<lambda>\<alpha>. TVar (h \<alpha>))) E\<close>.  In the case \<open>\<lambda>x.M'\<close> the context \<open>{x : \<alpha>}E'\<close> is
  \<open>\<lbrace>x : TVar \<alpha>\<rbrace> env_drop x E\<close>, and in the else branch the substitution \<open>[\<rho>' := {x : \<gamma>}\<rho>]\<close> for
  the row variable \<open>\<rho>'\<close> of \<open>E\<close> is \<open>esingle (erow E) (\<lbrace>x : TVar \<gamma>\<rbrace> Env fmempty \<rho>)\<close>, with
  \<open>PVar(\<rho>) = PVar(\<rho>') \<union> {x}\<close> (note G31).  In the case \<open>M \<circ> N\<close> the quantified set is the set of
  the general type variables of \<open>\<rho>\<theta>\<^sub>1\<close> that are not in \<open>Ftv(E\<theta>\<^sub>1) - {\<alpha>\<^sub>1, \<dots>, \<alpha>\<^sub>n}\<close> and occur in
  the type of one binding of \<open>\<rho>\<theta>\<^sub>1\<close>, that is, the set of the variables quantified by the
  closure (note G32).  The fresh environment type variables have the prohibited variables of
  note G33.  Each rule that ends with a call gives the result of the call, with the
  substitutions composed; the other rules give failure when a call fails.
\<close>

inductive infer :: "tvar fset \<Rightarrow> envty \<Rightarrow> trm \<Rightarrow> ty \<Rightarrow> (tvar + evar) fset \<Rightarrow>
    (subst \<times> (tvar + evar) fset) option \<Rightarrow> bool" where
  Var: "inj_on h (fset As) \<Longrightarrow> (\<forall>\<alpha> \<in> fset As. Inl (h \<alpha>) |\<notin>| V) \<Longrightarrow> Inr \<rho> |\<notin>| V \<Longrightarrow>
    pvar \<rho> = {|x|} \<Longrightarrow>
    unify (TEnv (esubst (qsubst (fset As) (\<lambda>\<alpha>. TVar (h \<alpha>))) E)) (TEnv (\<lbrace>x : A\<rbrace> Env fmempty \<rho>))
      (finsert (Inr \<rho>) (V |\<union>| (\<lambda>\<alpha>. Inl (h \<alpha>)) |`| As)) r \<Longrightarrow>
    infer As E (Var x) A V r"
| App: "Inl \<alpha> |\<notin>| V \<Longrightarrow> infer As E M (TVar \<alpha> \<rightarrow> B) (finsert (Inl \<alpha>) V) (Some (\<theta>\<^sub>1, V\<^sub>1)) \<Longrightarrow>
    infer As (esubst \<theta>\<^sub>1 E) N (fst \<theta>\<^sub>1 \<alpha>) V\<^sub>1 r \<Longrightarrow>
    infer As E (App M N) B V (map_option (\<lambda>(\<theta>\<^sub>2, V\<^sub>2). (\<theta>\<^sub>1 \<circ>\<^sub>s \<theta>\<^sub>2, V\<^sub>2)) r)"
| App_fail: "Inl \<alpha> |\<notin>| V \<Longrightarrow> infer As E M (TVar \<alpha> \<rightarrow> B) (finsert (Inl \<alpha>) V) None \<Longrightarrow>
    infer As E (App M N) B V None"
| LamB: "elookup E x = Some A\<^sub>0 \<Longrightarrow> Inl \<alpha> |\<notin>| V \<Longrightarrow> Inl \<beta> |\<notin>| V \<Longrightarrow> \<alpha> \<noteq> \<beta> \<Longrightarrow>
    infer As (\<lbrace>x : TVar \<alpha>\<rbrace> env_drop x E) M (TVar \<beta>) (finsert (Inl \<alpha>) (finsert (Inl \<beta>) V))
      (Some (\<theta>\<^sub>1, V\<^sub>1)) \<Longrightarrow>
    unify (tsubst \<theta>\<^sub>1 C) (tsubst \<theta>\<^sub>1 (TVar \<alpha> \<rightarrow> TVar \<beta>)) V\<^sub>1 r \<Longrightarrow>
    infer As E (Lam x M) C V (map_option (\<lambda>(\<theta>\<^sub>2, V\<^sub>2). (\<theta>\<^sub>1 \<circ>\<^sub>s \<theta>\<^sub>2, V\<^sub>2)) r)"
| LamB_fail: "elookup E x = Some A\<^sub>0 \<Longrightarrow> Inl \<alpha> |\<notin>| V \<Longrightarrow> Inl \<beta> |\<notin>| V \<Longrightarrow> \<alpha> \<noteq> \<beta> \<Longrightarrow>
    infer As (\<lbrace>x : TVar \<alpha>\<rbrace> env_drop x E) M (TVar \<beta>) (finsert (Inl \<alpha>) (finsert (Inl \<beta>) V)) None \<Longrightarrow>
    infer As E (Lam x M) C V None"
| LamP: "elookup E x = None \<Longrightarrow> x |\<in>| pvar (erow E) \<Longrightarrow> infer As E (Lam x M) C V None"
| LamU: "elookup E x = None \<Longrightarrow> x |\<notin>| pvar (erow E) \<Longrightarrow>
    Inl \<alpha> |\<notin>| V \<Longrightarrow> Inl \<beta> |\<notin>| V \<Longrightarrow> Inl \<gamma> |\<notin>| V \<Longrightarrow> \<alpha> \<noteq> \<beta> \<Longrightarrow> \<alpha> \<noteq> \<gamma> \<Longrightarrow> \<beta> \<noteq> \<gamma> \<Longrightarrow>
    Inr \<rho> |\<notin>| V \<Longrightarrow> pvar \<rho> = finsert x (pvar (erow E)) \<Longrightarrow>
    \<sigma> = esingle (erow E) (\<lbrace>x : TVar \<gamma>\<rbrace> Env fmempty \<rho>) \<Longrightarrow>
    infer As (\<lbrace>x : TVar \<alpha>\<rbrace> env_drop x (esubst \<sigma> E)) M (TVar \<beta>)
      (finsert (Inl \<alpha>) (finsert (Inl \<beta>) (finsert (Inl \<gamma>) (finsert (Inr \<rho>) V)))) (Some (\<theta>\<^sub>1, V\<^sub>1)) \<Longrightarrow>
    unify (tsubst \<theta>\<^sub>1 (tsubst \<sigma> C)) (tsubst \<theta>\<^sub>1 (TVar \<alpha> \<rightarrow> TVar \<beta>)) V\<^sub>1 r \<Longrightarrow>
    infer As E (Lam x M) C V (map_option (\<lambda>(\<theta>\<^sub>2, V\<^sub>2). (\<sigma> \<circ>\<^sub>s \<theta>\<^sub>1 \<circ>\<^sub>s \<theta>\<^sub>2, V\<^sub>2)) r)"
| LamU_fail: "elookup E x = None \<Longrightarrow> x |\<notin>| pvar (erow E) \<Longrightarrow>
    Inl \<alpha> |\<notin>| V \<Longrightarrow> Inl \<beta> |\<notin>| V \<Longrightarrow> Inl \<gamma> |\<notin>| V \<Longrightarrow> \<alpha> \<noteq> \<beta> \<Longrightarrow> \<alpha> \<noteq> \<gamma> \<Longrightarrow> \<beta> \<noteq> \<gamma> \<Longrightarrow>
    Inr \<rho> |\<notin>| V \<Longrightarrow> pvar \<rho> = finsert x (pvar (erow E)) \<Longrightarrow>
    \<sigma> = esingle (erow E) (\<lbrace>x : TVar \<gamma>\<rbrace> Env fmempty \<rho>) \<Longrightarrow>
    infer As (\<lbrace>x : TVar \<alpha>\<rbrace> env_drop x (esubst \<sigma> E)) M (TVar \<beta>)
      (finsert (Inl \<alpha>) (finsert (Inl \<beta>) (finsert (Inl \<gamma>) (finsert (Inr \<rho>) V)))) None \<Longrightarrow>
    infer As E (Lam x M) C V None"
| Id: "inj_on h (fset As) \<Longrightarrow> (\<forall>\<alpha> \<in> fset As. Inl (h \<alpha>) |\<notin>| V) \<Longrightarrow>
    unify (TEnv (esubst (qsubst (fset As) (\<lambda>\<alpha>. TVar (h \<alpha>))) E)) A (V |\<union>| (\<lambda>\<alpha>. Inl (h \<alpha>)) |`| As) r \<Longrightarrow>
    infer As E Id A V r"
| Comp: "Inr \<rho> |\<notin>| V \<Longrightarrow> pvar \<rho> = {||} \<Longrightarrow>
    infer As E N (TEnv (Env fmempty \<rho>)) (finsert (Inr \<rho>) V) (Some (\<theta>\<^sub>1, V\<^sub>1)) \<Longrightarrow>
    infer (Abs_fset (clos_vars (snd \<theta>\<^sub>1 \<rho>) ({\<beta>. Inl \<beta> \<in> ftv_env (esubst \<theta>\<^sub>1 E)} - fset As)))
      (snd \<theta>\<^sub>1 \<rho>) M (tsubst \<theta>\<^sub>1 B) V\<^sub>1 r \<Longrightarrow>
    infer As E (Comp M N) B V (map_option (\<lambda>(\<theta>\<^sub>2, V\<^sub>2). (\<theta>\<^sub>1 \<circ>\<^sub>s \<theta>\<^sub>2, V\<^sub>2)) r)"
| Comp_fail: "Inr \<rho> |\<notin>| V \<Longrightarrow> pvar \<rho> = {||} \<Longrightarrow>
    infer As E N (TEnv (Env fmempty \<rho>)) (finsert (Inr \<rho>) V) None \<Longrightarrow>
    infer As E (Comp M N) B V None"
| Extn: "Inl \<alpha> |\<notin>| V \<Longrightarrow> Inl \<gamma> |\<notin>| V \<Longrightarrow> \<alpha> \<noteq> \<gamma> \<Longrightarrow> Inr \<rho> |\<notin>| V \<Longrightarrow> pvar \<rho> = {|x|} \<Longrightarrow>
    infer As E M (TVar \<alpha>) (finsert (Inl \<alpha>) (finsert (Inl \<gamma>) (finsert (Inr \<rho>) V))) (Some (\<theta>\<^sub>1, V\<^sub>1)) \<Longrightarrow>
    infer As (esubst \<theta>\<^sub>1 E) N (TEnv (\<lbrace>x : TVar \<gamma>\<rbrace> Env fmempty \<rho>)) V\<^sub>1 (Some (\<theta>\<^sub>2, V\<^sub>2)) \<Longrightarrow>
    unify (tsubst \<theta>\<^sub>2 (tsubst \<theta>\<^sub>1 A)) (TEnv (\<lbrace>x : tsubst \<theta>\<^sub>2 (fst \<theta>\<^sub>1 \<alpha>)\<rbrace> snd \<theta>\<^sub>2 \<rho>)) V\<^sub>2 r \<Longrightarrow>
    infer As E (Extn M x N) A V (map_option (\<lambda>(\<theta>\<^sub>3, V\<^sub>3). (\<theta>\<^sub>1 \<circ>\<^sub>s \<theta>\<^sub>2 \<circ>\<^sub>s \<theta>\<^sub>3, V\<^sub>3)) r)"
| Extn_fail1: "Inl \<alpha> |\<notin>| V \<Longrightarrow> Inl \<gamma> |\<notin>| V \<Longrightarrow> \<alpha> \<noteq> \<gamma> \<Longrightarrow> Inr \<rho> |\<notin>| V \<Longrightarrow> pvar \<rho> = {|x|} \<Longrightarrow>
    infer As E M (TVar \<alpha>) (finsert (Inl \<alpha>) (finsert (Inl \<gamma>) (finsert (Inr \<rho>) V))) None \<Longrightarrow>
    infer As E (Extn M x N) A V None"
| Extn_fail2: "Inl \<alpha> |\<notin>| V \<Longrightarrow> Inl \<gamma> |\<notin>| V \<Longrightarrow> \<alpha> \<noteq> \<gamma> \<Longrightarrow> Inr \<rho> |\<notin>| V \<Longrightarrow> pvar \<rho> = {|x|} \<Longrightarrow>
    infer As E M (TVar \<alpha>) (finsert (Inl \<alpha>) (finsert (Inl \<gamma>) (finsert (Inr \<rho>) V))) (Some (\<theta>\<^sub>1, V\<^sub>1)) \<Longrightarrow>
    infer As (esubst \<theta>\<^sub>1 E) N (TEnv (\<lbrace>x : TVar \<gamma>\<rbrace> Env fmempty \<rho>)) V\<^sub>1 None \<Longrightarrow>
    infer As E (Extn M x N) A V None"

lemmas Definition_25 = infer.intros

text \<open>The assumptions of Definition 25 on the inputs (note G33), in the dual convention: the
  types are well formed, the variables of the inputs are used, and no quantified \<open>\<alpha>\<^sub>i\<close> occurs
  in \<open>A\<close>.\<close>

definition infer_inv :: "tvar fset \<Rightarrow> envty \<Rightarrow> ty \<Rightarrow> (tvar + evar) fset \<Rightarrow> bool" where
  "infer_inv As E A V \<longleftrightarrow> valid_env E \<and> valid_ty A \<and> Inl ` fset As \<subseteq> fset V \<and>
     ftv_env E \<subseteq> fset V \<and> ftv A \<subseteq> fset V \<and> (\<forall>\<alpha> \<in> fset As. Inl \<alpha> \<notin> ftv A)"

text \<open>\<open>res_on X V \<theta> V'\<close>: \<open>\<theta>\<close> is valid, the used set grows from \<open>V\<close> to \<open>V'\<close>, the variables of
  \<open>\<theta>\<close> are used, and each of them is in \<open>X\<close> or is a new used variable.  The properties of an
  output of Lemma 9 (note G36) are \<open>infer_res\<close>, with \<open>X = Ftv(\<forall>\<alpha>\<^sub>1\<dots>\<forall>\<alpha>\<^sub>n.E) \<union> Ftv(A)\<close>: in
  the dual convention, \<open>\<V>' \<subseteq> \<V>\<close> is \<open>V \<subseteq> V'\<close>, \<open>var(\<theta>) \<inter> \<V>' = \<emptyset>\<close> is \<open>var(\<theta>) \<subseteq> V'\<close>,
  and \<open>var(\<theta>) \<subseteq> Ftv(\<forall>\<alpha>\<^sub>1\<dots>\<forall>\<alpha>\<^sub>n.E) \<union> Ftv(A) \<union> \<V>\<close> is \<open>var(\<theta>) \<subseteq> X \<union> (V' - V)\<close>.\<close>

definition res_on :: "(tvar + evar) set \<Rightarrow> (tvar + evar) fset \<Rightarrow> subst \<Rightarrow> (tvar + evar) fset \<Rightarrow> bool" where
  "res_on X V \<theta> V' \<longleftrightarrow> valid_subst \<theta> \<and> fset V \<subseteq> fset V' \<and> svar \<theta> \<subseteq> fset V' \<and>
     svar \<theta> \<subseteq> X \<union> (fset V' - fset V)"

definition infer_res :: "tvar fset \<Rightarrow> envty \<Rightarrow> ty \<Rightarrow> (tvar + evar) fset \<Rightarrow> subst \<Rightarrow>
    (tvar + evar) fset \<Rightarrow> bool" where
  "infer_res As E A V \<theta> V' \<longleftrightarrow> res_on ((ftv_env E - Inl ` fset As) \<union> ftv A) V \<theta> V'"

subsection \<open>Facts for Lemma 9 and the theorems\<close>

lemma res_on_weaken:
  assumes "res_on X' W \<theta> V'" and "fset V \<subseteq> fset W" and "X' \<subseteq> X \<union> (fset W - fset V)"
  shows "res_on X V \<theta> V'"
  using assms unfolding res_on_def by blast

lemma res_on_comp:
  assumes r1: "res_on X V \<theta>\<^sub>1 V\<^sub>1" and r2: "res_on X' V\<^sub>1 \<theta>\<^sub>2 V\<^sub>2" and X': "X' \<subseteq> X \<union> (fset V\<^sub>1 - fset V)"
  shows "res_on X V (\<theta>\<^sub>1 \<circ>\<^sub>s \<theta>\<^sub>2) V\<^sub>2"
proof -
  from r1 have v1: "valid_subst \<theta>\<^sub>1" and V01: "fset V \<subseteq> fset V\<^sub>1" and s1V: "svar \<theta>\<^sub>1 \<subseteq> fset V\<^sub>1"
    and s1X: "svar \<theta>\<^sub>1 \<subseteq> X \<union> (fset V\<^sub>1 - fset V)"
    by (simp_all add: res_on_def)
  from r2 have v2: "valid_subst \<theta>\<^sub>2" and V12: "fset V\<^sub>1 \<subseteq> fset V\<^sub>2" and s2V: "svar \<theta>\<^sub>2 \<subseteq> fset V\<^sub>2"
    and s2X: "svar \<theta>\<^sub>2 \<subseteq> X' \<union> (fset V\<^sub>2 - fset V\<^sub>1)"
    by (simp_all add: res_on_def)
  have s: "svar (\<theta>\<^sub>1 \<circ>\<^sub>s \<theta>\<^sub>2) \<subseteq> svar \<theta>\<^sub>1 \<union> svar \<theta>\<^sub>2" by (rule svar_scomp)
  have "valid_subst (\<theta>\<^sub>1 \<circ>\<^sub>s \<theta>\<^sub>2)" using v1 v2 by (rule valid_scomp)
  moreover have "fset V \<subseteq> fset V\<^sub>2" using V01 V12 by (rule subset_trans)
  moreover have "svar (\<theta>\<^sub>1 \<circ>\<^sub>s \<theta>\<^sub>2) \<subseteq> fset V\<^sub>2" using s s1V s2V V12 by blast
  moreover have "svar (\<theta>\<^sub>1 \<circ>\<^sub>s \<theta>\<^sub>2) \<subseteq> X \<union> (fset V\<^sub>2 - fset V)" using s s1X s2X X' V01 V12 by blast
  ultimately show ?thesis by (simp add: res_on_def)
qed

lemma infer_res_As:
  assumes res: "infer_res As E A V \<theta> V'" and inv: "infer_inv As E A V"
  shows "\<forall>\<alpha> \<in> fset As. Inl \<alpha> \<notin> svar \<theta>"
proof
  fix \<alpha>
  assume \<alpha>: "\<alpha> \<in> fset As"
  have "svar \<theta> \<subseteq> (ftv_env E - Inl ` fset As) \<union> ftv A \<union> (fset V' - fset V)"
    using res by (simp add: infer_res_def res_on_def)
  moreover have "Inl \<alpha> \<in> fset V" and "Inl \<alpha> \<notin> ftv A" using inv \<alpha> by (auto simp: infer_inv_def)
  ultimately show "Inl \<alpha> \<notin> svar \<theta>" using \<alpha> by blast
qed

lemma res_on_As:
  assumes "res_on X V \<theta> V'" and "Inl ` fset As \<subseteq> fset V" and "\<forall>\<alpha> \<in> fset As. Inl \<alpha> \<notin> X"
  shows "\<forall>\<alpha> \<in> fset As. Inl \<alpha> \<notin> svar \<theta>"
  using assms unfolding res_on_def by blast

lemma unify_res_on:
  assumes "valid_ty A" and "valid_ty B" and "ftv A \<union> ftv B \<subseteq> fset V"
    and "unify A B V (Some (\<theta>, V'))"
  shows "res_on (ftv A \<union> ftv B) V \<theta> V'"
proof -
  have "valid_subst \<theta>" using Theorem_4(2)[OF assms(4)] by (simp add: ty_unifier_def)
  with Proposition_3[OF assms] show ?thesis by (simp add: res_on_def)
qed

lemma scomp_assoc: "(\<theta> \<circ>\<^sub>s \<tau>) \<circ>\<^sub>s \<mu> = \<theta> \<circ>\<^sub>s (\<tau> \<circ>\<^sub>s \<mu>)"
  by (rule subst_eqI) (simp add: tsubst_scomp)

lemma ftv_fst_svar: "ftv (fst \<theta> \<alpha>) \<subseteq> insert (Inl \<alpha>) (svar \<theta>)"
  using ftv_vimg_svar[of \<theta> "Inl \<alpha>"] by simp

lemma ftv_snd_svar: "ftv_env (snd \<theta> \<rho>) \<subseteq> insert (Inr \<rho>) (svar \<theta>)"
  using ftv_vimg_svar[of \<theta> "Inr \<rho>"] by simp

lemma svar_esingle: "svar (esingle \<rho> E) \<subseteq> insert (Inr \<rho>) (ftv_env E)"
proof -
  have "sdom (esingle \<rho> E) \<subseteq> {Inr \<rho>}" by (rule sdom_esingle)
  moreover have "vimg (esingle \<rho> E) (Inr \<rho>) = TEnv E" by (simp add: esingle_def)
  ultimately show ?thesis by (auto simp: svar_def)
qed

lemma ftv_env_drop: "ftv_env (env_drop x E) \<subseteq> ftv_env E"
  by (cases E) (auto simp: ftv_env_iff split: if_splits)

lemma ftv_ext_drop: "ftv_env (\<lbrace>x : A\<rbrace> env_drop x E) \<subseteq> ftv A \<union> ftv_env E"
proof -
  have "x |\<notin>| edom (env_drop x E)" by simp
  then have "ftv_env (\<lbrace>x : A\<rbrace> env_drop x E) = ftv A \<union> ftv_env (env_drop x E)" by (rule ftv_env_ext)
  then show ?thesis using ftv_env_drop[of x E] by blast
qed

lemma valid_ext_drop:
  assumes "valid_env E" and "x |\<in>| pvar (erow E)" and "valid_ty A"
  shows "valid_env (\<lbrace>x : A\<rbrace> env_drop x E)"
proof -
  have "x |\<notin>| edom (env_drop x E)" by simp
  moreover have "valid_env (env_drop x E)" using assms(1) by (rule valid_env_drop)
  ultimately show ?thesis using assms(2,3) by (simp add: valid_env_ext)
qed

lemma edom_pvar: "valid_env E \<Longrightarrow> x |\<in>| edom E \<Longrightarrow> x |\<in>| pvar (erow E)"
  by (cases E) auto

lemma ftv_single_env: "ftv_env (\<lbrace>x : A\<rbrace> Env fmempty \<rho>) = insert (Inr \<rho>) (ftv A)"
proof -
  have "x |\<notin>| edom (Env fmempty \<rho>)" by simp
  then have "ftv_env (\<lbrace>x : A\<rbrace> Env fmempty \<rho>) = ftv A \<union> ftv_env (Env fmempty \<rho>)" by (rule ftv_env_ext)
  then show ?thesis by simp
qed

lemma valid_single_env: "x |\<in>| pvar \<rho> \<Longrightarrow> valid_ty A \<Longrightarrow> valid_env (\<lbrace>x : A\<rbrace> Env fmempty \<rho>)"
  by (simp add: valid_env_ext)

text \<open>The renaming \<open>E[\<alpha>\<^sub>i := \<alpha>'\<^sub>i]\<close> of the cases \<open>x\<close> and \<open>id\<close>.\<close>

lemma ftv_esubst_qsubst_ren:
  "ftv_env (esubst (qsubst (fset As) (\<lambda>\<alpha>. TVar (h \<alpha>))) E) \<subseteq>
     (ftv_env E - Inl ` fset As) \<union> (\<lambda>\<alpha>. Inl (h \<alpha>)) ` fset As"
proof
  fix w
  assume "w \<in> ftv_env (esubst (qsubst (fset As) (\<lambda>\<alpha>. TVar (h \<alpha>))) E)"
  then obtain v where v: "v \<in> ftv_env E" and w: "w \<in> ftv (vimg (qsubst (fset As) (\<lambda>\<alpha>. TVar (h \<alpha>))) v)"
    using ftv_esubst by blast
  show "w \<in> (ftv_env E - Inl ` fset As) \<union> (\<lambda>\<alpha>. Inl (h \<alpha>)) ` fset As"
  proof (cases v)
    case (Inl \<alpha>)
    then show ?thesis using v w by (auto simp: qsubst_def split: if_splits)
  next
    case (Inr \<rho>)
    then show ?thesis using v w by (auto simp: qsubst_def)
  qed
qed

lemma valid_qsubst_ren: "valid_subst (qsubst (fset As) (\<lambda>\<alpha>. TVar (h \<alpha>)))"
  by (rule valid_qsubst) simp_all

subsection \<open>The invariants of the cases of Definition 25\<close>

text \<open>For each case, the assumptions of Definition 25 hold for the recursive calls, the
  assumptions of Theorem 3 for the calls of unify, and Lemma 9 for the output if it holds for
  the outputs of the calls.  The cases \<open>x\<close> and \<open>id\<close>:\<close>

lemma Var_unify_inv:
  assumes inv: "infer_inv As E A V" and h: "\<forall>\<alpha> \<in> fset As. Inl (h \<alpha>) |\<notin>| V"
    and \<rho>: "Inr \<rho> |\<notin>| V" and px: "pvar \<rho> = {|x|}"
  defines "E' \<equiv> esubst (qsubst (fset As) (\<lambda>\<alpha>. TVar (h \<alpha>))) E"
    and "V\<^sub>0 \<equiv> finsert (Inr \<rho>) (V |\<union>| (\<lambda>\<alpha>. Inl (h \<alpha>)) |`| As)"
  shows "valid_ty (TEnv E')" and "valid_ty (TEnv (\<lbrace>x : A\<rbrace> Env fmempty \<rho>))"
    and "ftv (TEnv E') \<union> ftv (TEnv (\<lbrace>x : A\<rbrace> Env fmempty \<rho>)) \<subseteq> fset V\<^sub>0"
    and "res_on (ftv (TEnv E') \<union> ftv (TEnv (\<lbrace>x : A\<rbrace> Env fmempty \<rho>))) V\<^sub>0 \<theta> V' \<Longrightarrow> infer_res As E A V \<theta> V'"
proof -
  have vE: "valid_env E" and vA: "valid_ty A" and EV: "ftv_env E \<subseteq> fset V" and AV: "ftv A \<subseteq> fset V"
    using inv by (simp_all add: infer_inv_def)
  show "valid_ty (TEnv E')" unfolding E'_def using vE by (simp add: valid_esubst valid_qsubst_ren)
  show "valid_ty (TEnv (\<lbrace>x : A\<rbrace> Env fmempty \<rho>))" using vA px by (simp add: valid_single_env)
  have E': "ftv_env E' \<subseteq> (ftv_env E - Inl ` fset As) \<union> (\<lambda>\<alpha>. Inl (h \<alpha>)) ` fset As"
    unfolding E'_def by (rule ftv_esubst_qsubst_ren)
  have hV0: "(\<lambda>\<alpha>. Inl (h \<alpha>)) ` fset As \<subseteq> fset V\<^sub>0 - fset V" using h by (auto simp: V\<^sub>0_def)
  have \<rho>V0: "Inr \<rho> \<in> fset V\<^sub>0 - fset V" using \<rho> by (simp add: V\<^sub>0_def)
  have VV0: "fset V \<subseteq> fset V\<^sub>0" by (auto simp: V\<^sub>0_def)
  have ftvx: "ftv (TEnv (\<lbrace>x : A\<rbrace> Env fmempty \<rho>)) = insert (Inr \<rho>) (ftv A)"
    by (simp add: ftv_single_env)
  have E'V0: "ftv_env E' \<subseteq> fset V\<^sub>0" using E' hV0 VV0 EV by blast
  show "ftv (TEnv E') \<union> ftv (TEnv (\<lbrace>x : A\<rbrace> Env fmempty \<rho>)) \<subseteq> fset V\<^sub>0"
    using E'V0 \<rho>V0 VV0 AV by (auto simp: ftvx)
  show "infer_res As E A V \<theta> V'"
    if r: "res_on (ftv (TEnv E') \<union> ftv (TEnv (\<lbrace>x : A\<rbrace> Env fmempty \<rho>))) V\<^sub>0 \<theta> V'"
  proof -
    have "ftv (TEnv E') \<union> ftv (TEnv (\<lbrace>x : A\<rbrace> Env fmempty \<rho>)) \<subseteq>
        ((ftv_env E - Inl ` fset As) \<union> ftv A) \<union> (fset V\<^sub>0 - fset V)"
      using E' hV0 \<rho>V0 by (auto simp: ftvx)
    with r VV0 show ?thesis unfolding infer_res_def by (rule res_on_weaken)
  qed
qed

lemma Id_unify_inv:
  assumes inv: "infer_inv As E A V" and h: "\<forall>\<alpha> \<in> fset As. Inl (h \<alpha>) |\<notin>| V"
  defines "E' \<equiv> esubst (qsubst (fset As) (\<lambda>\<alpha>. TVar (h \<alpha>))) E"
    and "V\<^sub>0 \<equiv> V |\<union>| (\<lambda>\<alpha>. Inl (h \<alpha>)) |`| As"
  shows "valid_ty (TEnv E')" and "valid_ty A" and "ftv (TEnv E') \<union> ftv A \<subseteq> fset V\<^sub>0"
    and "res_on (ftv (TEnv E') \<union> ftv A) V\<^sub>0 \<theta> V' \<Longrightarrow> infer_res As E A V \<theta> V'"
proof -
  have vE: "valid_env E" and vA: "valid_ty A" and EV: "ftv_env E \<subseteq> fset V" and AV: "ftv A \<subseteq> fset V"
    using inv by (simp_all add: infer_inv_def)
  show "valid_ty (TEnv E')" unfolding E'_def using vE by (simp add: valid_esubst valid_qsubst_ren)
  show "valid_ty A" by (rule vA)
  have E': "ftv_env E' \<subseteq> (ftv_env E - Inl ` fset As) \<union> (\<lambda>\<alpha>. Inl (h \<alpha>)) ` fset As"
    unfolding E'_def by (rule ftv_esubst_qsubst_ren)
  have hV0: "(\<lambda>\<alpha>. Inl (h \<alpha>)) ` fset As \<subseteq> fset V\<^sub>0 - fset V" using h by (auto simp: V\<^sub>0_def)
  have VV0: "fset V \<subseteq> fset V\<^sub>0" by (auto simp: V\<^sub>0_def)
  have E'V0: "ftv_env E' \<subseteq> fset V\<^sub>0" using E' hV0 VV0 EV by blast
  show "ftv (TEnv E') \<union> ftv A \<subseteq> fset V\<^sub>0" using E'V0 VV0 AV by auto
  show "infer_res As E A V \<theta> V'" if r: "res_on (ftv (TEnv E') \<union> ftv A) V\<^sub>0 \<theta> V'"
  proof -
    have "ftv (TEnv E') \<union> ftv A \<subseteq> ((ftv_env E - Inl ` fset As) \<union> ftv A) \<union> (fset V\<^sub>0 - fset V)"
      using E' hV0 by auto
    with r VV0 show ?thesis unfolding infer_res_def by (rule res_on_weaken)
  qed
qed

text \<open>The case \<open>M N\<close>.\<close>

lemma App_inv:
  assumes inv: "infer_inv As E B V" and \<alpha>: "Inl \<alpha> |\<notin>| V"
  shows "infer_inv As E (TVar \<alpha> \<rightarrow> B) (finsert (Inl \<alpha>) V)"
    and "infer_res As E (TVar \<alpha> \<rightarrow> B) (finsert (Inl \<alpha>) V) \<theta>\<^sub>1 V\<^sub>1 \<Longrightarrow>
      infer_inv As (esubst \<theta>\<^sub>1 E) (fst \<theta>\<^sub>1 \<alpha>) V\<^sub>1"
    and "infer_res As E (TVar \<alpha> \<rightarrow> B) (finsert (Inl \<alpha>) V) \<theta>\<^sub>1 V\<^sub>1 \<Longrightarrow>
      infer_res As (esubst \<theta>\<^sub>1 E) (fst \<theta>\<^sub>1 \<alpha>) V\<^sub>1 \<theta>\<^sub>2 V\<^sub>2 \<Longrightarrow> infer_res As E B V (\<theta>\<^sub>1 \<circ>\<^sub>s \<theta>\<^sub>2) V\<^sub>2"
proof -
  have vE: "valid_env E" and vB: "valid_ty B" and AsV: "Inl ` fset As \<subseteq> fset V"
    and EV: "ftv_env E \<subseteq> fset V" and BV: "ftv B \<subseteq> fset V" and AsB: "\<forall>\<beta> \<in> fset As. Inl \<beta> \<notin> ftv B"
    using inv by (simp_all add: infer_inv_def)
  have \<alpha>As: "\<alpha> \<notin> fset As" using \<alpha> AsV by auto
  show inv1: "infer_inv As E (TVar \<alpha> \<rightarrow> B) (finsert (Inl \<alpha>) V)"
    using vE vB AsV EV BV AsB \<alpha>As by (auto simp: infer_inv_def)
  let ?X = "(ftv_env E - Inl ` fset As) \<union> ftv B"
  have weak: "res_on ?X V \<theta>\<^sub>1 V\<^sub>1" if r1: "infer_res As E (TVar \<alpha> \<rightarrow> B) (finsert (Inl \<alpha>) V) \<theta>\<^sub>1 V\<^sub>1"
    using r1[unfolded infer_res_def] by (rule res_on_weaken) (use \<alpha> in auto)
  show inv2: "infer_inv As (esubst \<theta>\<^sub>1 E) (fst \<theta>\<^sub>1 \<alpha>) V\<^sub>1"
    if r1: "infer_res As E (TVar \<alpha> \<rightarrow> B) (finsert (Inl \<alpha>) V) \<theta>\<^sub>1 V\<^sub>1"
  proof -
    have r: "res_on ?X V \<theta>\<^sub>1 V\<^sub>1" using r1 by (rule weak)
    have v1: "valid_subst \<theta>\<^sub>1" and VV1: "fset V \<subseteq> fset V\<^sub>1" and s1: "svar \<theta>\<^sub>1 \<subseteq> fset V\<^sub>1"
      and s1X: "svar \<theta>\<^sub>1 \<subseteq> ?X \<union> (fset V\<^sub>1 - fset V)"
      using r by (simp_all add: res_on_def)
    have \<alpha>V1: "Inl \<alpha> \<in> fset V\<^sub>1"
      using r1 by (auto simp: infer_res_def res_on_def)
    have As1: "\<forall>\<beta> \<in> fset As. Inl \<beta> \<notin> svar \<theta>\<^sub>1" using s1X AsV AsB by blast
    have f\<alpha>: "ftv (fst \<theta>\<^sub>1 \<alpha>) \<subseteq> insert (Inl \<alpha>) (svar \<theta>\<^sub>1)" by (rule ftv_fst_svar)
    have fE: "ftv_env (esubst \<theta>\<^sub>1 E) \<subseteq> ftv_env E \<union> svar \<theta>\<^sub>1" by (rule ftv_esubst_svar)
    show ?thesis unfolding infer_inv_def
    proof (intro conjI)
      show "valid_env (esubst \<theta>\<^sub>1 E)" using v1 vE by (rule valid_esubst)
      show "valid_ty (fst \<theta>\<^sub>1 \<alpha>)" using v1 by (rule valid_substD(1))
      show "Inl ` fset As \<subseteq> fset V\<^sub>1" using AsV VV1 by blast
      show "ftv_env (esubst \<theta>\<^sub>1 E) \<subseteq> fset V\<^sub>1" using fE EV VV1 s1 by blast
      show "ftv (fst \<theta>\<^sub>1 \<alpha>) \<subseteq> fset V\<^sub>1" using f\<alpha> s1 \<alpha>V1 by blast
      show "\<forall>\<beta> \<in> fset As. Inl \<beta> \<notin> ftv (fst \<theta>\<^sub>1 \<alpha>)" using f\<alpha> As1 \<alpha>As by auto
    qed
  qed
  show "infer_res As E B V (\<theta>\<^sub>1 \<circ>\<^sub>s \<theta>\<^sub>2) V\<^sub>2"
    if r1: "infer_res As E (TVar \<alpha> \<rightarrow> B) (finsert (Inl \<alpha>) V) \<theta>\<^sub>1 V\<^sub>1"
      and r2: "infer_res As (esubst \<theta>\<^sub>1 E) (fst \<theta>\<^sub>1 \<alpha>) V\<^sub>1 \<theta>\<^sub>2 V\<^sub>2"
  proof -
    have r: "res_on ?X V \<theta>\<^sub>1 V\<^sub>1" using r1 by (rule weak)
    have s1X: "svar \<theta>\<^sub>1 \<subseteq> ?X \<union> (fset V\<^sub>1 - fset V)" using r by (simp add: res_on_def)
    have \<alpha>V1: "Inl \<alpha> \<in> fset V\<^sub>1 - fset V" using r1 \<alpha> by (auto simp: infer_res_def res_on_def)
    have "ftv (fst \<theta>\<^sub>1 \<alpha>) \<subseteq> insert (Inl \<alpha>) (svar \<theta>\<^sub>1)" by (rule ftv_fst_svar)
    moreover have "ftv_env (esubst \<theta>\<^sub>1 E) \<subseteq> ftv_env E \<union> svar \<theta>\<^sub>1" by (rule ftv_esubst_svar)
    ultimately have "(ftv_env (esubst \<theta>\<^sub>1 E) - Inl ` fset As) \<union> ftv (fst \<theta>\<^sub>1 \<alpha>) \<subseteq> ?X \<union> (fset V\<^sub>1 - fset V)"
      using s1X \<alpha>V1 by blast
    with r r2[unfolded infer_res_def] show ?thesis unfolding infer_res_def by (rule res_on_comp)
  qed
qed

text \<open>The case \<open>\<lambda>x.M\<close> when \<open>E\<^sub>0\<close> binds \<open>x\<close>; the other branch is reduced to this one with
  \<open>E\<^sub>0 = E[\<rho>' := {x : \<gamma>}\<rho>]\<close> below.\<close>

lemma Lam_inv:
  assumes inv: "infer_inv As E\<^sub>0 C V" and x: "elookup E\<^sub>0 x = Some A\<^sub>0"
    and \<alpha>: "Inl \<alpha> |\<notin>| V" and \<beta>: "Inl \<beta> |\<notin>| V" and \<alpha>\<beta>: "\<alpha> \<noteq> \<beta>"
  shows "infer_inv As (\<lbrace>x : TVar \<alpha>\<rbrace> env_drop x E\<^sub>0) (TVar \<beta>) (finsert (Inl \<alpha>) (finsert (Inl \<beta>) V))"
    and "infer_res As (\<lbrace>x : TVar \<alpha>\<rbrace> env_drop x E\<^sub>0) (TVar \<beta>) (finsert (Inl \<alpha>) (finsert (Inl \<beta>) V)) \<theta>\<^sub>1 V\<^sub>1 \<Longrightarrow>
      valid_ty (tsubst \<theta>\<^sub>1 C) \<and> valid_ty (tsubst \<theta>\<^sub>1 (TVar \<alpha> \<rightarrow> TVar \<beta>)) \<and>
      ftv (tsubst \<theta>\<^sub>1 C) \<union> ftv (tsubst \<theta>\<^sub>1 (TVar \<alpha> \<rightarrow> TVar \<beta>)) \<subseteq> fset V\<^sub>1"
    and "infer_res As (\<lbrace>x : TVar \<alpha>\<rbrace> env_drop x E\<^sub>0) (TVar \<beta>) (finsert (Inl \<alpha>) (finsert (Inl \<beta>) V)) \<theta>\<^sub>1 V\<^sub>1 \<Longrightarrow>
      res_on (ftv (tsubst \<theta>\<^sub>1 C) \<union> ftv (tsubst \<theta>\<^sub>1 (TVar \<alpha> \<rightarrow> TVar \<beta>))) V\<^sub>1 \<theta>\<^sub>2 V\<^sub>2 \<Longrightarrow>
      infer_res As E\<^sub>0 C V (\<theta>\<^sub>1 \<circ>\<^sub>s \<theta>\<^sub>2) V\<^sub>2"
proof -
  have vE: "valid_env E\<^sub>0" and vC: "valid_ty C" and AsV: "Inl ` fset As \<subseteq> fset V"
    and EV: "ftv_env E\<^sub>0 \<subseteq> fset V" and CV: "ftv C \<subseteq> fset V" and AsC: "\<forall>\<gamma> \<in> fset As. Inl \<gamma> \<notin> ftv C"
    using inv by (simp_all add: infer_inv_def)
  have \<beta>As: "\<beta> \<notin> fset As" using \<beta> AsV by auto
  have "x |\<in>| edom E\<^sub>0" using x by (cases E\<^sub>0) (auto intro: fmdomI)
  with vE have xp: "x |\<in>| pvar (erow E\<^sub>0)" by (rule edom_pvar)
  have ftvE': "ftv_env (\<lbrace>x : TVar \<alpha>\<rbrace> env_drop x E\<^sub>0) \<subseteq> insert (Inl \<alpha>) (ftv_env E\<^sub>0)"
    using ftv_ext_drop[of x "TVar \<alpha>" E\<^sub>0] by simp
  show "infer_inv As (\<lbrace>x : TVar \<alpha>\<rbrace> env_drop x E\<^sub>0) (TVar \<beta>) (finsert (Inl \<alpha>) (finsert (Inl \<beta>) V))"
    using vE xp AsV EV ftvE' \<beta>As by (auto simp: infer_inv_def valid_ext_drop)
  let ?V' = "finsert (Inl \<alpha>) (finsert (Inl \<beta>) V)"
  let ?X = "(ftv_env E\<^sub>0 - Inl ` fset As) \<union> ftv C"
  have weak: "res_on ?X V \<theta>\<^sub>1 V\<^sub>1" and \<alpha>\<beta>V1: "Inl \<alpha> \<in> fset V\<^sub>1 - fset V" "Inl \<beta> \<in> fset V\<^sub>1 - fset V"
    if r1: "infer_res As (\<lbrace>x : TVar \<alpha>\<rbrace> env_drop x E\<^sub>0) (TVar \<beta>) ?V' \<theta>\<^sub>1 V\<^sub>1"
  proof -
    have sub: "(ftv_env (\<lbrace>x : TVar \<alpha>\<rbrace> env_drop x E\<^sub>0) - Inl ` fset As) \<union> ftv (TVar \<beta>) \<subseteq>
        ?X \<union> (fset ?V' - fset V)"
      using ftvE' \<alpha> \<beta> by auto
    show "res_on ?X V \<theta>\<^sub>1 V\<^sub>1" by (rule res_on_weaken[OF r1[unfolded infer_res_def] _ sub]) auto
    show "Inl \<alpha> \<in> fset V\<^sub>1 - fset V" "Inl \<beta> \<in> fset V\<^sub>1 - fset V"
      using r1 \<alpha> \<beta> by (auto simp: infer_res_def res_on_def)
  qed
  show "valid_ty (tsubst \<theta>\<^sub>1 C) \<and> valid_ty (tsubst \<theta>\<^sub>1 (TVar \<alpha> \<rightarrow> TVar \<beta>)) \<and>
      ftv (tsubst \<theta>\<^sub>1 C) \<union> ftv (tsubst \<theta>\<^sub>1 (TVar \<alpha> \<rightarrow> TVar \<beta>)) \<subseteq> fset V\<^sub>1"
    if r1: "infer_res As (\<lbrace>x : TVar \<alpha>\<rbrace> env_drop x E\<^sub>0) (TVar \<beta>) ?V' \<theta>\<^sub>1 V\<^sub>1"
  proof -
    have r: "res_on ?X V \<theta>\<^sub>1 V\<^sub>1" using r1 by (rule weak)
    then have v1: "valid_subst \<theta>\<^sub>1" and VV1: "fset V \<subseteq> fset V\<^sub>1" and s1: "svar \<theta>\<^sub>1 \<subseteq> fset V\<^sub>1"
      by (simp_all add: res_on_def)
    have fC: "ftv (tsubst \<theta>\<^sub>1 C) \<subseteq> ftv C \<union> svar \<theta>\<^sub>1" by (rule ftv_tsubst_svar)
    have fab: "ftv (tsubst \<theta>\<^sub>1 (TVar \<alpha> \<rightarrow> TVar \<beta>)) \<subseteq> ftv (TVar \<alpha> \<rightarrow> TVar \<beta>) \<union> svar \<theta>\<^sub>1"
      by (rule ftv_tsubst_svar)
    have "valid_ty (tsubst \<theta>\<^sub>1 C)" using v1 vC by (rule valid_tsubst)
    moreover have "valid_ty (tsubst \<theta>\<^sub>1 (TVar \<alpha> \<rightarrow> TVar \<beta>))" using v1 by (rule valid_tsubst) simp
    moreover have "ftv (tsubst \<theta>\<^sub>1 C) \<union> ftv (tsubst \<theta>\<^sub>1 (TVar \<alpha> \<rightarrow> TVar \<beta>)) \<subseteq> fset V\<^sub>1"
      using fC fab s1 CV VV1 \<alpha>\<beta>V1[OF r1] by auto
    ultimately show ?thesis by blast
  qed
  show "infer_res As E\<^sub>0 C V (\<theta>\<^sub>1 \<circ>\<^sub>s \<theta>\<^sub>2) V\<^sub>2"
    if r1: "infer_res As (\<lbrace>x : TVar \<alpha>\<rbrace> env_drop x E\<^sub>0) (TVar \<beta>) ?V' \<theta>\<^sub>1 V\<^sub>1"
      and r2: "res_on (ftv (tsubst \<theta>\<^sub>1 C) \<union> ftv (tsubst \<theta>\<^sub>1 (TVar \<alpha> \<rightarrow> TVar \<beta>))) V\<^sub>1 \<theta>\<^sub>2 V\<^sub>2"
  proof -
    have r: "res_on ?X V \<theta>\<^sub>1 V\<^sub>1" using r1 by (rule weak)
    have s1X: "svar \<theta>\<^sub>1 \<subseteq> ?X \<union> (fset V\<^sub>1 - fset V)" using r by (simp add: res_on_def)
    have "ftv (tsubst \<theta>\<^sub>1 C) \<subseteq> ftv C \<union> svar \<theta>\<^sub>1" by (rule ftv_tsubst_svar)
    moreover have "ftv (tsubst \<theta>\<^sub>1 (TVar \<alpha> \<rightarrow> TVar \<beta>)) \<subseteq> ftv (TVar \<alpha> \<rightarrow> TVar \<beta>) \<union> svar \<theta>\<^sub>1"
      by (rule ftv_tsubst_svar)
    ultimately have "ftv (tsubst \<theta>\<^sub>1 C) \<union> ftv (tsubst \<theta>\<^sub>1 (TVar \<alpha> \<rightarrow> TVar \<beta>)) \<subseteq> ?X \<union> (fset V\<^sub>1 - fset V)"
      using s1X \<alpha>\<beta>V1[OF r1] by auto
    with r r2 show ?thesis unfolding infer_res_def by (rule res_on_comp)
  qed
qed

text \<open>The substitution \<open>[\<rho>' := {x : \<gamma>}\<rho>]\<close> of the case \<open>\<lambda>x.M\<close> when \<open>E\<close> has no \<open>x\<close>-binding.\<close>

lemma LamU_subst:
  assumes inv: "infer_inv As E C V" and x: "x |\<notin>| pvar (erow E)"
    and \<gamma>: "Inl \<gamma> |\<notin>| V" and \<rho>: "Inr \<rho> |\<notin>| V" and p\<rho>: "pvar \<rho> = finsert x (pvar (erow E))"
  defines "\<sigma> \<equiv> esingle (erow E) (\<lbrace>x : TVar \<gamma>\<rbrace> Env fmempty \<rho>)"
    and "W \<equiv> finsert (Inl \<gamma>) (finsert (Inr \<rho>) V)"
  shows "valid_subst \<sigma>" and "elookup (esubst \<sigma> E) x = Some (TVar \<gamma>)"
    and "infer_inv As (esubst \<sigma> E) (tsubst \<sigma> C) W"
    and "\<forall>\<alpha> \<in> fset As. Inl \<alpha> \<notin> svar \<sigma>"
    and "infer_res As (esubst \<sigma> E) (tsubst \<sigma> C) W \<theta> V' \<Longrightarrow> infer_res As E C V (\<sigma> \<circ>\<^sub>s \<theta>) V'"
proof -
  have vE: "valid_env E" and vC: "valid_ty C" and AsV: "Inl ` fset As \<subseteq> fset V"
    and EV: "ftv_env E \<subseteq> fset V" and CV: "ftv C \<subseteq> fset V" and AsC: "\<forall>\<alpha> \<in> fset As. Inl \<alpha> \<notin> ftv C"
    using inv by (simp_all add: infer_inv_def)
  have x\<rho>: "x |\<in>| pvar \<rho>" using p\<rho> by simp
  show v\<sigma>: "valid_subst \<sigma>"
    unfolding \<sigma>_def valid_esingle_iff using x x\<rho> p\<rho> by (auto simp: valid_single_env)
  have row: "Inr (erow E) \<in> ftv_env E" by (cases E) simp
  have s\<sigma>: "svar \<sigma> \<subseteq> {Inr (erow E), Inl \<gamma>, Inr \<rho>}"
    using svar_esingle[of "erow E" "\<lbrace>x : TVar \<gamma>\<rbrace> Env fmempty \<rho>"] unfolding \<sigma>_def
    by (auto simp: ftv_single_env)
  show "elookup (esubst \<sigma> E) x = Some (TVar \<gamma>)"
    by (simp add: \<sigma>_def elookup_esubst esingle_def)
  have \<gamma>As: "\<gamma> \<notin> fset As" using \<gamma> AsV by auto
  show As\<sigma>: "\<forall>\<alpha> \<in> fset As. Inl \<alpha> \<notin> svar \<sigma>" using s\<sigma> \<gamma>As by auto
  have fE: "ftv_env (esubst \<sigma> E) \<subseteq> ftv_env E \<union> svar \<sigma>" by (rule ftv_esubst_svar)
  have fC: "ftv (tsubst \<sigma> C) \<subseteq> ftv C \<union> svar \<sigma>" by (rule ftv_tsubst_svar)
  show "infer_inv As (esubst \<sigma> E) (tsubst \<sigma> C) W" unfolding infer_inv_def
  proof (intro conjI)
    show "valid_env (esubst \<sigma> E)" using v\<sigma> vE by (rule valid_esubst)
    show "valid_ty (tsubst \<sigma> C)" using v\<sigma> vC by (rule valid_tsubst)
    show "Inl ` fset As \<subseteq> fset W" using AsV by (auto simp: W_def)
    show "ftv_env (esubst \<sigma> E) \<subseteq> fset W" using fE s\<sigma> row EV by (auto simp: W_def)
    show "ftv (tsubst \<sigma> C) \<subseteq> fset W" using fC s\<sigma> row EV CV by (auto simp: W_def)
    show "\<forall>\<alpha> \<in> fset As. Inl \<alpha> \<notin> ftv (tsubst \<sigma> C)" using fC As\<sigma> AsC by blast
  qed
  show "infer_res As E C V (\<sigma> \<circ>\<^sub>s \<theta>) V'" if r: "infer_res As (esubst \<sigma> E) (tsubst \<sigma> C) W \<theta> V'"
  proof -
  let ?X = "(ftv_env E - Inl ` fset As) \<union> ftv C"
  have r\<sigma>: "res_on ?X V \<sigma> W"
    unfolding res_on_def using v\<sigma> s\<sigma> row EV \<gamma> \<rho> by (auto simp: W_def)
  have "(ftv_env (esubst \<sigma> E) - Inl ` fset As) \<union> ftv (tsubst \<sigma> C) \<subseteq> ?X \<union> (fset W - fset V)"
    using fE fC s\<sigma> row \<gamma> \<rho> by (auto simp: W_def)
  with r\<sigma> r[unfolded infer_res_def] show ?thesis
    unfolding infer_res_def by (rule res_on_comp)
  qed
qed

text \<open>The case \<open>M \<circ> N\<close>.  The quantified set \<open>{\<beta>\<^sub>1, \<dots>, \<beta>\<^sub>m}\<close> of the second call consists of type
  variables that do not occur in \<open>B\<theta>\<^sub>1\<close> (note G33), so the assumptions of Definition 25 hold
  for it.\<close>

abbreviation comp_qvars :: "tvar fset \<Rightarrow> envty \<Rightarrow> subst \<Rightarrow> evar \<Rightarrow> tvar fset" where
  "comp_qvars As E \<theta>\<^sub>1 \<rho> \<equiv>
     Abs_fset (clos_vars (snd \<theta>\<^sub>1 \<rho>) ({\<beta>. Inl \<beta> \<in> ftv_env (esubst \<theta>\<^sub>1 E)} - fset As))"

lemma fset_comp_qvars:
  "fset (comp_qvars As E \<theta>\<^sub>1 \<rho>) = clos_vars (snd \<theta>\<^sub>1 \<rho>) ({\<beta>. Inl \<beta> \<in> ftv_env (esubst \<theta>\<^sub>1 E)} - fset As)"
  by (simp add: Abs_fset_inverse)

lemma Comp_inv:
  assumes inv: "infer_inv As E B V" and \<rho>: "Inr \<rho> |\<notin>| V" and p\<rho>: "pvar \<rho> = {||}"
  shows "infer_inv As E (TEnv (Env fmempty \<rho>)) (finsert (Inr \<rho>) V)"
    and "infer_res As E (TEnv (Env fmempty \<rho>)) (finsert (Inr \<rho>) V) \<theta>\<^sub>1 V\<^sub>1 \<Longrightarrow>
      infer_inv (comp_qvars As E \<theta>\<^sub>1 \<rho>) (snd \<theta>\<^sub>1 \<rho>) (tsubst \<theta>\<^sub>1 B) V\<^sub>1"
    and "infer_res As E (TEnv (Env fmempty \<rho>)) (finsert (Inr \<rho>) V) \<theta>\<^sub>1 V\<^sub>1 \<Longrightarrow>
      infer_res (comp_qvars As E \<theta>\<^sub>1 \<rho>) (snd \<theta>\<^sub>1 \<rho>) (tsubst \<theta>\<^sub>1 B) V\<^sub>1 \<theta>\<^sub>2 V\<^sub>2 \<Longrightarrow>
      infer_res As E B V (\<theta>\<^sub>1 \<circ>\<^sub>s \<theta>\<^sub>2) V\<^sub>2"
proof -
  have vE: "valid_env E" and vB: "valid_ty B" and AsV: "Inl ` fset As \<subseteq> fset V"
    and EV: "ftv_env E \<subseteq> fset V" and BV: "ftv B \<subseteq> fset V" and AsB: "\<forall>\<beta> \<in> fset As. Inl \<beta> \<notin> ftv B"
    using inv by (simp_all add: infer_inv_def)
  show "infer_inv As E (TEnv (Env fmempty \<rho>)) (finsert (Inr \<rho>) V)"
    using vE AsV EV p\<rho> by (auto simp: infer_inv_def)
  let ?X = "(ftv_env E - Inl ` fset As) \<union> ftv B"
  let ?X1 = "(ftv_env E - Inl ` fset As) \<union> ftv (TEnv (Env fmempty \<rho>))"
  let ?F = "{\<beta>. Inl \<beta> \<in> ftv_env (esubst \<theta>\<^sub>1 E)} - fset As"
  let ?Q = "clos_vars (snd \<theta>\<^sub>1 \<rho>) ?F"
  have facts: "valid_subst \<theta>\<^sub>1" "fset V \<subseteq> fset V\<^sub>1" "Inr \<rho> \<in> fset V\<^sub>1 - fset V" "svar \<theta>\<^sub>1 \<subseteq> fset V\<^sub>1"
    "svar \<theta>\<^sub>1 \<subseteq> (ftv_env E - Inl ` fset As) \<union> {Inr \<rho>} \<union> (fset V\<^sub>1 - fset (finsert (Inr \<rho>) V))"
    "res_on ?X V \<theta>\<^sub>1 V\<^sub>1"
    if r1: "infer_res As E (TEnv (Env fmempty \<rho>)) (finsert (Inr \<rho>) V) \<theta>\<^sub>1 V\<^sub>1"
  proof -
    have r: "res_on ?X1 (finsert (Inr \<rho>) V) \<theta>\<^sub>1 V\<^sub>1" using r1 by (simp add: infer_res_def)
    then show "valid_subst \<theta>\<^sub>1" "fset V \<subseteq> fset V\<^sub>1" "Inr \<rho> \<in> fset V\<^sub>1 - fset V" "svar \<theta>\<^sub>1 \<subseteq> fset V\<^sub>1"
      "svar \<theta>\<^sub>1 \<subseteq> (ftv_env E - Inl ` fset As) \<union> {Inr \<rho>} \<union> (fset V\<^sub>1 - fset (finsert (Inr \<rho>) V))"
      using \<rho> by (auto simp: res_on_def)
    have sub: "?X1 \<subseteq> ?X \<union> (fset (finsert (Inr \<rho>) V) - fset V)" using \<rho> by auto
    show "res_on ?X V \<theta>\<^sub>1 V\<^sub>1" by (rule res_on_weaken[OF r _ sub]) auto
  qed
  show "infer_inv (comp_qvars As E \<theta>\<^sub>1 \<rho>) (snd \<theta>\<^sub>1 \<rho>) (tsubst \<theta>\<^sub>1 B) V\<^sub>1"
    if r1: "infer_res As E (TEnv (Env fmempty \<rho>)) (finsert (Inr \<rho>) V) \<theta>\<^sub>1 V\<^sub>1"
  proof -
    note f = facts[OF r1]
    have v1: "valid_subst \<theta>\<^sub>1" and VV1: "fset V \<subseteq> fset V\<^sub>1" and \<rho>V1: "Inr \<rho> \<in> fset V\<^sub>1 - fset V"
      and s1: "svar \<theta>\<^sub>1 \<subseteq> fset V\<^sub>1"
      and s1X: "svar \<theta>\<^sub>1 \<subseteq> (ftv_env E - Inl ` fset As) \<union> {Inr \<rho>} \<union> (fset V\<^sub>1 - fset (finsert (Inr \<rho>) V))"
      using f by simp_all
    have As1: "\<forall>\<alpha> \<in> fset As. Inl \<alpha> \<notin> svar \<theta>\<^sub>1" using s1X AsV by auto
    have f\<rho>: "ftv_env (snd \<theta>\<^sub>1 \<rho>) \<subseteq> insert (Inr \<rho>) (svar \<theta>\<^sub>1)" by (rule ftv_snd_svar)
    have fB: "ftv (tsubst \<theta>\<^sub>1 B) \<subseteq> ftv B \<union> svar \<theta>\<^sub>1" by (rule ftv_tsubst_svar)
    have Q\<rho>: "Inl \<beta> \<in> ftv_env (snd \<theta>\<^sub>1 \<rho>)" if "\<beta> \<in> ?Q" for \<beta> using that by (rule clos_vars_Ftv)
    have noB: "Inl \<beta> \<notin> ftv (tsubst \<theta>\<^sub>1 B)" if \<beta>Q: "\<beta> \<in> ?Q" for \<beta>
    proof
      assume \<beta>B: "Inl \<beta> \<in> ftv (tsubst \<theta>\<^sub>1 B)"
      have \<beta>F: "\<beta> \<notin> ?F" using \<beta>Q by (simp add: clos_vars_def)
      have \<beta>\<rho>: "Inl \<beta> \<in> ftv_env (snd \<theta>\<^sub>1 \<rho>)" using \<beta>Q by (rule Q\<rho>)
      from \<beta>B obtain v where v: "v \<in> ftv B" and \<beta>v: "Inl \<beta> \<in> ftv (vimg \<theta>\<^sub>1 v)"
        using ftv_tsubst by blast
      have vV: "v \<in> fset V" using v BV by blast
      show False
      proof (cases "v \<in> sdom \<theta>\<^sub>1")
        case vdom: True
        then have "v \<in> svar \<theta>\<^sub>1" using sdom_subset_svar by blast
        with s1X vV \<rho> have vfE: "v \<in> ftv_env E" by auto
        have "ftv (vimg \<theta>\<^sub>1 v) \<subseteq> ftv_env (esubst \<theta>\<^sub>1 E)" using v1 vE vfE by (rule ftv_vimg_esubst)
        with \<beta>v have \<beta>E: "Inl \<beta> \<in> ftv_env (esubst \<theta>\<^sub>1 E)" by blast
        show False
        proof (cases "\<beta> \<in> fset As")
          case True
          have "ftv (vimg \<theta>\<^sub>1 v) \<subseteq> svar \<theta>\<^sub>1" using vdom by (rule ftv_vimg_subset_svar)
          with \<beta>v As1 True show False by blast
        next
          case False
          with \<beta>E \<beta>F show False by simp
        qed
      next
        case vdom: False
        then have "vimg \<theta>\<^sub>1 v = var_ty v" by (simp add: in_sdom_vimg)
        with \<beta>v have v\<beta>: "v = Inl \<beta>" by simp
        show False
        proof (cases "\<beta> \<in> fset As")
          case True
          with v v\<beta> AsB show False by auto
        next
          case \<beta>As: False
          have \<rho>dom: "Inr \<rho> \<in> sdom \<theta>\<^sub>1"
          proof (rule ccontr)
            assume "Inr \<rho> \<notin> sdom \<theta>\<^sub>1"
            then have "vimg \<theta>\<^sub>1 (Inr \<rho>) = var_ty (Inr \<rho>)" by (simp add: in_sdom_vimg)
            then have "snd \<theta>\<^sub>1 \<rho> = Env fmempty \<rho>" by simp
            with \<beta>\<rho> show False by simp
          qed
          then have "ftv (vimg \<theta>\<^sub>1 (Inr \<rho>)) \<subseteq> svar \<theta>\<^sub>1" by (rule ftv_vimg_subset_svar)
          with \<beta>\<rho> have "Inl \<beta> \<in> svar \<theta>\<^sub>1" by auto
          with s1X vV v\<beta> have \<beta>E0: "Inl \<beta> \<in> ftv_env E" by auto
          have "ftv (vimg \<theta>\<^sub>1 (Inl \<beta>)) \<subseteq> ftv_env (esubst \<theta>\<^sub>1 E)" using v1 vE \<beta>E0 by (rule ftv_vimg_esubst)
          moreover have "vimg \<theta>\<^sub>1 (Inl \<beta>) = TVar \<beta>" using vdom v\<beta> by (simp add: in_sdom_vimg)
          ultimately have "Inl \<beta> \<in> ftv_env (esubst \<theta>\<^sub>1 E)" by simp
          with \<beta>As \<beta>F show False by simp
        qed
      qed
    qed
    show ?thesis unfolding infer_inv_def fset_comp_qvars
    proof (intro conjI)
      show "valid_env (snd \<theta>\<^sub>1 \<rho>)" using v1 by (rule valid_substD(2))
      show "valid_ty (tsubst \<theta>\<^sub>1 B)" using v1 vB by (rule valid_tsubst)
      show "Inl ` ?Q \<subseteq> fset V\<^sub>1" using Q\<rho> f\<rho> s1 \<rho>V1 by blast
      show "ftv_env (snd \<theta>\<^sub>1 \<rho>) \<subseteq> fset V\<^sub>1" using f\<rho> s1 \<rho>V1 by blast
      show "ftv (tsubst \<theta>\<^sub>1 B) \<subseteq> fset V\<^sub>1" using fB BV VV1 s1 by blast
      show "\<forall>\<beta> \<in> ?Q. Inl \<beta> \<notin> ftv (tsubst \<theta>\<^sub>1 B)" using noB by blast
    qed
  qed
  show "infer_res As E B V (\<theta>\<^sub>1 \<circ>\<^sub>s \<theta>\<^sub>2) V\<^sub>2"
    if r1: "infer_res As E (TEnv (Env fmempty \<rho>)) (finsert (Inr \<rho>) V) \<theta>\<^sub>1 V\<^sub>1"
      and r2: "infer_res (comp_qvars As E \<theta>\<^sub>1 \<rho>) (snd \<theta>\<^sub>1 \<rho>) (tsubst \<theta>\<^sub>1 B) V\<^sub>1 \<theta>\<^sub>2 V\<^sub>2"
  proof -
    note f = facts[OF r1]
    have r: "res_on ?X V \<theta>\<^sub>1 V\<^sub>1" using f by simp
    have s1X: "svar \<theta>\<^sub>1 \<subseteq> ?X \<union> (fset V\<^sub>1 - fset V)" using r by (simp add: res_on_def)
    have \<rho>V1: "Inr \<rho> \<in> fset V\<^sub>1 - fset V" using f by simp
    have f\<rho>: "ftv_env (snd \<theta>\<^sub>1 \<rho>) \<subseteq> insert (Inr \<rho>) (svar \<theta>\<^sub>1)" by (rule ftv_snd_svar)
    have fB: "ftv (tsubst \<theta>\<^sub>1 B) \<subseteq> ftv B \<union> svar \<theta>\<^sub>1" by (rule ftv_tsubst_svar)
    have "(ftv_env (snd \<theta>\<^sub>1 \<rho>) - Inl ` fset (comp_qvars As E \<theta>\<^sub>1 \<rho>)) \<union> ftv (tsubst \<theta>\<^sub>1 B) \<subseteq>
        ?X \<union> (fset V\<^sub>1 - fset V)"
      using f\<rho> fB s1X \<rho>V1 by blast
    with r r2[unfolded infer_res_def] show ?thesis unfolding infer_res_def by (rule res_on_comp)
  qed
qed

text \<open>The case \<open>(M/x)\<cdot>N\<close>.\<close>

lemma Extn_inv:
  assumes inv: "infer_inv As E A V" and \<alpha>: "Inl \<alpha> |\<notin>| V" and \<gamma>: "Inl \<gamma> |\<notin>| V" and \<alpha>\<gamma>: "\<alpha> \<noteq> \<gamma>"
    and \<rho>: "Inr \<rho> |\<notin>| V" and px: "pvar \<rho> = {|x|}"
  shows "infer_inv As E (TVar \<alpha>) (finsert (Inl \<alpha>) (finsert (Inl \<gamma>) (finsert (Inr \<rho>) V)))"
    and "infer_res As E (TVar \<alpha>) (finsert (Inl \<alpha>) (finsert (Inl \<gamma>) (finsert (Inr \<rho>) V))) \<theta>\<^sub>1 V\<^sub>1 \<Longrightarrow>
      infer_inv As (esubst \<theta>\<^sub>1 E) (TEnv (\<lbrace>x : TVar \<gamma>\<rbrace> Env fmempty \<rho>)) V\<^sub>1"
    and "infer_res As E (TVar \<alpha>) (finsert (Inl \<alpha>) (finsert (Inl \<gamma>) (finsert (Inr \<rho>) V))) \<theta>\<^sub>1 V\<^sub>1 \<Longrightarrow>
      infer_res As (esubst \<theta>\<^sub>1 E) (TEnv (\<lbrace>x : TVar \<gamma>\<rbrace> Env fmempty \<rho>)) V\<^sub>1 \<theta>\<^sub>2 V\<^sub>2 \<Longrightarrow>
      valid_ty (tsubst \<theta>\<^sub>2 (tsubst \<theta>\<^sub>1 A)) \<and>
      valid_ty (TEnv (\<lbrace>x : tsubst \<theta>\<^sub>2 (fst \<theta>\<^sub>1 \<alpha>)\<rbrace> snd \<theta>\<^sub>2 \<rho>)) \<and>
      ftv (tsubst \<theta>\<^sub>2 (tsubst \<theta>\<^sub>1 A)) \<union> ftv (TEnv (\<lbrace>x : tsubst \<theta>\<^sub>2 (fst \<theta>\<^sub>1 \<alpha>)\<rbrace> snd \<theta>\<^sub>2 \<rho>)) \<subseteq> fset V\<^sub>2"
    and "infer_res As E (TVar \<alpha>) (finsert (Inl \<alpha>) (finsert (Inl \<gamma>) (finsert (Inr \<rho>) V))) \<theta>\<^sub>1 V\<^sub>1 \<Longrightarrow>
      infer_res As (esubst \<theta>\<^sub>1 E) (TEnv (\<lbrace>x : TVar \<gamma>\<rbrace> Env fmempty \<rho>)) V\<^sub>1 \<theta>\<^sub>2 V\<^sub>2 \<Longrightarrow>
      res_on (ftv (tsubst \<theta>\<^sub>2 (tsubst \<theta>\<^sub>1 A)) \<union> ftv (TEnv (\<lbrace>x : tsubst \<theta>\<^sub>2 (fst \<theta>\<^sub>1 \<alpha>)\<rbrace> snd \<theta>\<^sub>2 \<rho>)))
        V\<^sub>2 \<theta>\<^sub>3 V\<^sub>3 \<Longrightarrow>
      infer_res As E A V (\<theta>\<^sub>1 \<circ>\<^sub>s \<theta>\<^sub>2 \<circ>\<^sub>s \<theta>\<^sub>3) V\<^sub>3"
proof -
  have vE: "valid_env E" and vA: "valid_ty A" and AsV: "Inl ` fset As \<subseteq> fset V"
    and EV: "ftv_env E \<subseteq> fset V" and AV: "ftv A \<subseteq> fset V" and AsA: "\<forall>\<beta> \<in> fset As. Inl \<beta> \<notin> ftv A"
    using inv by (simp_all add: infer_inv_def)
  have \<alpha>As: "\<alpha> \<notin> fset As" and \<gamma>As: "\<gamma> \<notin> fset As" using \<alpha> \<gamma> AsV by auto
  let ?V0 = "finsert (Inl \<alpha>) (finsert (Inl \<gamma>) (finsert (Inr \<rho>) V))"
  let ?X = "(ftv_env E - Inl ` fset As) \<union> ftv A"
  let ?G = "TEnv (\<lbrace>x : TVar \<gamma>\<rbrace> Env fmempty \<rho>)"
  have fG: "ftv ?G = {Inr \<rho>, Inl \<gamma>}" by (simp add: ftv_single_env)
  show "infer_inv As E (TVar \<alpha>) ?V0" using vE AsV EV \<alpha>As by (auto simp: infer_inv_def)
  have facts1: "res_on ?X V \<theta>\<^sub>1 V\<^sub>1" "fset ?V0 \<subseteq> fset V\<^sub>1"
    if r1: "infer_res As E (TVar \<alpha>) ?V0 \<theta>\<^sub>1 V\<^sub>1"
  proof -
    have r: "res_on ((ftv_env E - Inl ` fset As) \<union> ftv (TVar \<alpha>)) ?V0 \<theta>\<^sub>1 V\<^sub>1"
      using r1 by (simp add: infer_res_def)
    have sub: "(ftv_env E - Inl ` fset As) \<union> ftv (TVar \<alpha>) \<subseteq> ?X \<union> (fset ?V0 - fset V)"
      using \<alpha> by auto
    show "res_on ?X V \<theta>\<^sub>1 V\<^sub>1" by (rule res_on_weaken[OF r _ sub]) auto
    show "fset ?V0 \<subseteq> fset V\<^sub>1" using r by (simp add: res_on_def)
  qed
  have inv2: "infer_inv As (esubst \<theta>\<^sub>1 E) ?G V\<^sub>1" if r1: "infer_res As E (TVar \<alpha>) ?V0 \<theta>\<^sub>1 V\<^sub>1"
  proof -
    note f = facts1[OF r1]
    have v1: "valid_subst \<theta>\<^sub>1" and s1: "svar \<theta>\<^sub>1 \<subseteq> fset V\<^sub>1" and VV1: "fset V \<subseteq> fset V\<^sub>1"
      using f(1) by (simp_all add: res_on_def)
    have fE: "ftv_env (esubst \<theta>\<^sub>1 E) \<subseteq> ftv_env E \<union> svar \<theta>\<^sub>1" by (rule ftv_esubst_svar)
    show ?thesis unfolding infer_inv_def
    proof (intro conjI)
      show "valid_env (esubst \<theta>\<^sub>1 E)" using v1 vE by (rule valid_esubst)
      show "valid_ty ?G" using px by (simp add: valid_single_env)
      show "Inl ` fset As \<subseteq> fset V\<^sub>1" using AsV VV1 by blast
      show "ftv_env (esubst \<theta>\<^sub>1 E) \<subseteq> fset V\<^sub>1" using fE EV VV1 s1 by blast
      show "ftv ?G \<subseteq> fset V\<^sub>1" using f(2) by (auto simp: fG)
      show "\<forall>\<beta> \<in> fset As. Inl \<beta> \<notin> ftv ?G" using \<gamma>As by (auto simp: fG)
    qed
  qed
  show "infer_inv As (esubst \<theta>\<^sub>1 E) ?G V\<^sub>1" if r1: "infer_res As E (TVar \<alpha>) ?V0 \<theta>\<^sub>1 V\<^sub>1"
    using r1 by (rule inv2)
  have facts2: "svar \<theta>\<^sub>1 \<subseteq> ?X \<union> (fset V\<^sub>1 - fset V)" "svar \<theta>\<^sub>2 \<subseteq> ?X \<union> (fset V\<^sub>2 - fset V)"
    "valid_subst \<theta>\<^sub>1" "valid_subst \<theta>\<^sub>2" "fset V\<^sub>1 \<subseteq> fset V\<^sub>2" "svar \<theta>\<^sub>1 \<subseteq> fset V\<^sub>1" "svar \<theta>\<^sub>2 \<subseteq> fset V\<^sub>2"
    "Inl \<alpha> \<in> fset V\<^sub>1 - fset V" "Inr \<rho> \<in> fset V\<^sub>1 - fset V" "res_on ?X V (\<theta>\<^sub>1 \<circ>\<^sub>s \<theta>\<^sub>2) V\<^sub>2"
    if r1: "infer_res As E (TVar \<alpha>) ?V0 \<theta>\<^sub>1 V\<^sub>1"
      and r2: "infer_res As (esubst \<theta>\<^sub>1 E) ?G V\<^sub>1 \<theta>\<^sub>2 V\<^sub>2"
  proof -
    note f = facts1[OF r1]
    have s1X: "svar \<theta>\<^sub>1 \<subseteq> ?X \<union> (fset V\<^sub>1 - fset V)" using f(1) by (simp add: res_on_def)
    have r2': "res_on ((ftv_env (esubst \<theta>\<^sub>1 E) - Inl ` fset As) \<union> ftv ?G) V\<^sub>1 \<theta>\<^sub>2 V\<^sub>2"
      using r2 by (simp add: infer_res_def)
    have fE: "ftv_env (esubst \<theta>\<^sub>1 E) \<subseteq> ftv_env E \<union> svar \<theta>\<^sub>1" by (rule ftv_esubst_svar)
    have sub: "(ftv_env (esubst \<theta>\<^sub>1 E) - Inl ` fset As) \<union> ftv ?G \<subseteq> ?X \<union> (fset V\<^sub>1 - fset V)"
      using fE s1X f(2) \<gamma> \<rho> by (auto simp: fG)
    show "svar \<theta>\<^sub>1 \<subseteq> ?X \<union> (fset V\<^sub>1 - fset V)" by (rule s1X)
    have s2: "svar \<theta>\<^sub>2 \<subseteq> ((ftv_env (esubst \<theta>\<^sub>1 E) - Inl ` fset As) \<union> ftv ?G) \<union> (fset V\<^sub>2 - fset V\<^sub>1)"
      and V12: "fset V\<^sub>1 \<subseteq> fset V\<^sub>2" using r2' by (simp_all add: res_on_def)
    have V01: "fset V \<subseteq> fset V\<^sub>1" using f(1) by (simp add: res_on_def)
    show "svar \<theta>\<^sub>2 \<subseteq> ?X \<union> (fset V\<^sub>2 - fset V)" using s2 sub V01 V12 by blast
    show "valid_subst \<theta>\<^sub>1" "svar \<theta>\<^sub>1 \<subseteq> fset V\<^sub>1" using f(1) by (simp_all add: res_on_def)
    show "valid_subst \<theta>\<^sub>2" "fset V\<^sub>1 \<subseteq> fset V\<^sub>2" "svar \<theta>\<^sub>2 \<subseteq> fset V\<^sub>2" using r2' by (simp_all add: res_on_def)
    show "Inl \<alpha> \<in> fset V\<^sub>1 - fset V" "Inr \<rho> \<in> fset V\<^sub>1 - fset V" using f(2) \<alpha> \<rho> by auto
    show "res_on ?X V (\<theta>\<^sub>1 \<circ>\<^sub>s \<theta>\<^sub>2) V\<^sub>2" using f(1) r2' sub by (rule res_on_comp)
  qed
  have ftv3: "ftv (tsubst \<theta>\<^sub>2 (tsubst \<theta>\<^sub>1 A)) \<union> ftv (TEnv (\<lbrace>x : tsubst \<theta>\<^sub>2 (fst \<theta>\<^sub>1 \<alpha>)\<rbrace> snd \<theta>\<^sub>2 \<rho>)) \<subseteq>
      ftv A \<union> svar \<theta>\<^sub>1 \<union> svar \<theta>\<^sub>2 \<union> {Inl \<alpha>, Inr \<rho>}"
    if v2: "valid_subst \<theta>\<^sub>2"
  proof -
    have x2: "x |\<notin>| edom (snd \<theta>\<^sub>2 \<rho>)" using valid_substD(3)[OF v2, of \<rho>] px by auto
    have "ftv (tsubst \<theta>\<^sub>2 (tsubst \<theta>\<^sub>1 A)) \<subseteq> ftv (tsubst \<theta>\<^sub>1 A) \<union> svar \<theta>\<^sub>2" by (rule ftv_tsubst_svar)
    moreover have "ftv (tsubst \<theta>\<^sub>1 A) \<subseteq> ftv A \<union> svar \<theta>\<^sub>1" by (rule ftv_tsubst_svar)
    moreover have "ftv (TEnv (\<lbrace>x : tsubst \<theta>\<^sub>2 (fst \<theta>\<^sub>1 \<alpha>)\<rbrace> snd \<theta>\<^sub>2 \<rho>)) =
        ftv (tsubst \<theta>\<^sub>2 (fst \<theta>\<^sub>1 \<alpha>)) \<union> ftv_env (snd \<theta>\<^sub>2 \<rho>)"
      using x2 by (simp add: ftv_env_ext)
    moreover have "ftv (tsubst \<theta>\<^sub>2 (fst \<theta>\<^sub>1 \<alpha>)) \<subseteq> ftv (fst \<theta>\<^sub>1 \<alpha>) \<union> svar \<theta>\<^sub>2" by (rule ftv_tsubst_svar)
    moreover have "ftv (fst \<theta>\<^sub>1 \<alpha>) \<subseteq> insert (Inl \<alpha>) (svar \<theta>\<^sub>1)" by (rule ftv_fst_svar)
    moreover have "ftv_env (snd \<theta>\<^sub>2 \<rho>) \<subseteq> insert (Inr \<rho>) (svar \<theta>\<^sub>2)" by (rule ftv_snd_svar)
    ultimately show ?thesis by blast
  qed
  show "valid_ty (tsubst \<theta>\<^sub>2 (tsubst \<theta>\<^sub>1 A)) \<and>
      valid_ty (TEnv (\<lbrace>x : tsubst \<theta>\<^sub>2 (fst \<theta>\<^sub>1 \<alpha>)\<rbrace> snd \<theta>\<^sub>2 \<rho>)) \<and>
      ftv (tsubst \<theta>\<^sub>2 (tsubst \<theta>\<^sub>1 A)) \<union> ftv (TEnv (\<lbrace>x : tsubst \<theta>\<^sub>2 (fst \<theta>\<^sub>1 \<alpha>)\<rbrace> snd \<theta>\<^sub>2 \<rho>)) \<subseteq> fset V\<^sub>2"
    if r1: "infer_res As E (TVar \<alpha>) ?V0 \<theta>\<^sub>1 V\<^sub>1"
      and r2: "infer_res As (esubst \<theta>\<^sub>1 E) ?G V\<^sub>1 \<theta>\<^sub>2 V\<^sub>2"
  proof (intro conjI)
    note f = facts2[OF r1 r2]
    have VV1: "fset V \<subseteq> fset V\<^sub>1" using facts1(1)[OF r1] by (simp add: res_on_def)
    show "valid_ty (tsubst \<theta>\<^sub>2 (tsubst \<theta>\<^sub>1 A))" using f(3,4) vA by (simp add: valid_tsubst)
    have x2: "x |\<notin>| edom (snd \<theta>\<^sub>2 \<rho>)" using valid_substD(3)[OF f(4), of \<rho>] px by auto
    have xp2: "x |\<in>| pvar (erow (snd \<theta>\<^sub>2 \<rho>))" using valid_substD(4)[OF f(4), of \<rho>] px by auto
    show "valid_ty (TEnv (\<lbrace>x : tsubst \<theta>\<^sub>2 (fst \<theta>\<^sub>1 \<alpha>)\<rbrace> snd \<theta>\<^sub>2 \<rho>))"
      using x2 xp2 f(3,4) by (simp add: valid_env_ext valid_tsubst valid_substD(1,2))
    show "ftv (tsubst \<theta>\<^sub>2 (tsubst \<theta>\<^sub>1 A)) \<union> ftv (TEnv (\<lbrace>x : tsubst \<theta>\<^sub>2 (fst \<theta>\<^sub>1 \<alpha>)\<rbrace> snd \<theta>\<^sub>2 \<rho>)) \<subseteq> fset V\<^sub>2"
      using ftv3[OF f(4)] AV VV1 f(5-9) by blast
  qed
  show "infer_res As E A V (\<theta>\<^sub>1 \<circ>\<^sub>s \<theta>\<^sub>2 \<circ>\<^sub>s \<theta>\<^sub>3) V\<^sub>3"
    if r1: "infer_res As E (TVar \<alpha>) ?V0 \<theta>\<^sub>1 V\<^sub>1"
      and r2: "infer_res As (esubst \<theta>\<^sub>1 E) ?G V\<^sub>1 \<theta>\<^sub>2 V\<^sub>2"
      and r3: "res_on (ftv (tsubst \<theta>\<^sub>2 (tsubst \<theta>\<^sub>1 A)) \<union> ftv (TEnv (\<lbrace>x : tsubst \<theta>\<^sub>2 (fst \<theta>\<^sub>1 \<alpha>)\<rbrace> snd \<theta>\<^sub>2 \<rho>)))
        V\<^sub>2 \<theta>\<^sub>3 V\<^sub>3"
  proof -
    note f = facts2[OF r1 r2]
    have "ftv (tsubst \<theta>\<^sub>2 (tsubst \<theta>\<^sub>1 A)) \<union> ftv (TEnv (\<lbrace>x : tsubst \<theta>\<^sub>2 (fst \<theta>\<^sub>1 \<alpha>)\<rbrace> snd \<theta>\<^sub>2 \<rho>)) \<subseteq>
        ?X \<union> (fset V\<^sub>2 - fset V)"
      using ftv3[OF f(4)] f(1,2,5,8,9) by blast
    with f(10) r3 show ?thesis unfolding infer_res_def by (rule res_on_comp)
  qed
qed

lemma map_option_scompE:
  assumes "map_option (\<lambda>(\<theta>\<^sub>2, V\<^sub>2). (\<theta>\<^sub>1 \<circ>\<^sub>s \<theta>\<^sub>2, V\<^sub>2)) r = Some (\<theta>, V')"
  obtains \<theta>\<^sub>2 where "r = Some (\<theta>\<^sub>2, V')" and "\<theta> = \<theta>\<^sub>1 \<circ>\<^sub>s \<theta>\<^sub>2"
proof (cases r)
  case None
  with assms show ?thesis by simp
next
  case (Some p)
  obtain \<theta>\<^sub>2 V\<^sub>2 where p: "p = (\<theta>\<^sub>2, V\<^sub>2)" by (cases p)
  with assms Some have \<theta>: "\<theta> = \<theta>\<^sub>1 \<circ>\<^sub>s \<theta>\<^sub>2" and V': "V' = V\<^sub>2" by simp_all
  show ?thesis
  proof (rule that)
    show "r = Some (\<theta>\<^sub>2, V')" using Some p V' by simp
    show "\<theta> = \<theta>\<^sub>1 \<circ>\<^sub>s \<theta>\<^sub>2" by (rule \<theta>)
  qed
qed

subsection \<open>Lemma 9\<close>

text \<open>Lemma 9 (note G36) is proved by induction on the derivation of \<open>infer\<close>, with the
  lemmas above for the cases.\<close>

lemma infer_res_Some:
  "infer As E M A V r \<Longrightarrow> infer_inv As E A V \<Longrightarrow> r = Some (\<theta>, V') \<Longrightarrow> infer_res As E A V \<theta> V'"
proof (induction arbitrary: \<theta> V' rule: infer.induct)
  case (Var h As V \<rho> x E A r)
  note I = Var_unify_inv[OF Var.prems(1) Var.hyps(2-4)]
  have "unify (TEnv (esubst (qsubst (fset As) (\<lambda>\<alpha>. TVar (h \<alpha>))) E)) (TEnv (\<lbrace>x : A\<rbrace> Env fmempty \<rho>))
      (finsert (Inr \<rho>) (V |\<union>| (\<lambda>\<alpha>. Inl (h \<alpha>)) |`| As)) (Some (\<theta>, V'))"
    using Var.hyps(5) Var.prems(2) by simp
  then have "res_on (ftv (TEnv (esubst (qsubst (fset As) (\<lambda>\<alpha>. TVar (h \<alpha>))) E)) \<union>
      ftv (TEnv (\<lbrace>x : A\<rbrace> Env fmempty \<rho>))) (finsert (Inr \<rho>) (V |\<union>| (\<lambda>\<alpha>. Inl (h \<alpha>)) |`| As)) \<theta> V'"
    by (rule unify_res_on[OF I(1-3)])
  then show ?case by (rule I(4))
next
  case (App \<alpha> V As E M B \<theta>\<^sub>1 V\<^sub>1 N r)
  note I = App_inv[OF App.prems(1) App.hyps(1)]
  have r1: "infer_res As E (TVar \<alpha> \<rightarrow> B) (finsert (Inl \<alpha>) V) \<theta>\<^sub>1 V\<^sub>1"
    using App.IH(1)[OF I(1) refl] .
  from App.prems(2) obtain \<theta>\<^sub>2 where r: "r = Some (\<theta>\<^sub>2, V')" and \<theta>: "\<theta> = \<theta>\<^sub>1 \<circ>\<^sub>s \<theta>\<^sub>2"
    by (rule map_option_scompE)
  have r2: "infer_res As (esubst \<theta>\<^sub>1 E) (fst \<theta>\<^sub>1 \<alpha>) V\<^sub>1 \<theta>\<^sub>2 V'"
    using App.IH(2)[OF I(2)[OF r1] r] .
  show ?case unfolding \<theta> by (rule I(3)[OF r1 r2])
next
  case (LamB E x A\<^sub>0 \<alpha> V \<beta> As M \<theta>\<^sub>1 V\<^sub>1 C r)
  note I = Lam_inv[OF LamB.prems(1) LamB.hyps(1-4)]
  have r1: "infer_res As (\<lbrace>x : TVar \<alpha>\<rbrace> env_drop x E) (TVar \<beta>) (finsert (Inl \<alpha>) (finsert (Inl \<beta>) V))
      \<theta>\<^sub>1 V\<^sub>1"
    using LamB.IH[OF I(1) refl] .
  from LamB.prems(2) obtain \<theta>\<^sub>2 where r: "r = Some (\<theta>\<^sub>2, V')" and \<theta>: "\<theta> = \<theta>\<^sub>1 \<circ>\<^sub>s \<theta>\<^sub>2"
    by (rule map_option_scompE)
  have u: "unify (tsubst \<theta>\<^sub>1 C) (tsubst \<theta>\<^sub>1 (TVar \<alpha> \<rightarrow> TVar \<beta>)) V\<^sub>1 (Some (\<theta>\<^sub>2, V'))"
    using LamB.hyps(6) r by simp
  have v: "valid_ty (tsubst \<theta>\<^sub>1 C)" "valid_ty (tsubst \<theta>\<^sub>1 (TVar \<alpha> \<rightarrow> TVar \<beta>))"
    and f: "ftv (tsubst \<theta>\<^sub>1 C) \<union> ftv (tsubst \<theta>\<^sub>1 (TVar \<alpha> \<rightarrow> TVar \<beta>)) \<subseteq> fset V\<^sub>1"
    using I(2)[OF r1] by blast+
  have "res_on (ftv (tsubst \<theta>\<^sub>1 C) \<union> ftv (tsubst \<theta>\<^sub>1 (TVar \<alpha> \<rightarrow> TVar \<beta>))) V\<^sub>1 \<theta>\<^sub>2 V'"
    using v f u by (rule unify_res_on)
  then show ?case unfolding \<theta> by (rule I(3)[OF r1])
next
  case (LamU E x \<alpha> V \<beta> \<gamma> \<rho> \<sigma> As M \<theta>\<^sub>1 V\<^sub>1 C r)
  note S = LamU_subst[OF LamU.prems(1) LamU.hyps(2) LamU.hyps(5) LamU.hyps(9) LamU.hyps(10),
      folded LamU.hyps(11)]
  let ?W = "finsert (Inl \<gamma>) (finsert (Inr \<rho>) V)"
  have \<alpha>W: "Inl \<alpha> |\<notin>| ?W" and \<beta>W: "Inl \<beta> |\<notin>| ?W" using LamU.hyps(3,4,7,8) by auto
  note I = Lam_inv[OF S(3) S(2) \<alpha>W \<beta>W LamU.hyps(6)]
  have r1: "infer_res As (\<lbrace>x : TVar \<alpha>\<rbrace> env_drop x (esubst \<sigma> E)) (TVar \<beta>)
      (finsert (Inl \<alpha>) (finsert (Inl \<beta>) ?W)) \<theta>\<^sub>1 V\<^sub>1"
    using LamU.IH[OF I(1) refl] .
  from LamU.prems(2) obtain \<theta>\<^sub>2 where r: "r = Some (\<theta>\<^sub>2, V')" and \<theta>: "\<theta> = \<sigma> \<circ>\<^sub>s \<theta>\<^sub>1 \<circ>\<^sub>s \<theta>\<^sub>2"
    by (rule map_option_scompE)
  have u: "unify (tsubst \<theta>\<^sub>1 (tsubst \<sigma> C)) (tsubst \<theta>\<^sub>1 (TVar \<alpha> \<rightarrow> TVar \<beta>)) V\<^sub>1 (Some (\<theta>\<^sub>2, V'))"
    using LamU.hyps(13) r by simp
  have v: "valid_ty (tsubst \<theta>\<^sub>1 (tsubst \<sigma> C))" "valid_ty (tsubst \<theta>\<^sub>1 (TVar \<alpha> \<rightarrow> TVar \<beta>))"
    and f: "ftv (tsubst \<theta>\<^sub>1 (tsubst \<sigma> C)) \<union> ftv (tsubst \<theta>\<^sub>1 (TVar \<alpha> \<rightarrow> TVar \<beta>)) \<subseteq> fset V\<^sub>1"
    using I(2)[OF r1] by blast+
  have "res_on (ftv (tsubst \<theta>\<^sub>1 (tsubst \<sigma> C)) \<union> ftv (tsubst \<theta>\<^sub>1 (TVar \<alpha> \<rightarrow> TVar \<beta>))) V\<^sub>1 \<theta>\<^sub>2 V'"
    using v f u by (rule unify_res_on)
  then have "infer_res As (esubst \<sigma> E) (tsubst \<sigma> C) ?W (\<theta>\<^sub>1 \<circ>\<^sub>s \<theta>\<^sub>2) V'" by (rule I(3)[OF r1])
  then have "infer_res As E C V (\<sigma> \<circ>\<^sub>s (\<theta>\<^sub>1 \<circ>\<^sub>s \<theta>\<^sub>2)) V'" by (rule S(5))
  then show ?case unfolding \<theta> by (simp only: scomp_assoc)
next
  case (Id h As V E A r)
  note I = Id_unify_inv[OF Id.prems(1) Id.hyps(2)]
  have "unify (TEnv (esubst (qsubst (fset As) (\<lambda>\<alpha>. TVar (h \<alpha>))) E)) A
      (V |\<union>| (\<lambda>\<alpha>. Inl (h \<alpha>)) |`| As) (Some (\<theta>, V'))"
    using Id.hyps(3) Id.prems(2) by simp
  then have "res_on (ftv (TEnv (esubst (qsubst (fset As) (\<lambda>\<alpha>. TVar (h \<alpha>))) E)) \<union> ftv A)
      (V |\<union>| (\<lambda>\<alpha>. Inl (h \<alpha>)) |`| As) \<theta> V'"
    by (rule unify_res_on[OF I(1-3)])
  then show ?case by (rule I(4))
next
  case (Comp \<rho> V As E N \<theta>\<^sub>1 V\<^sub>1 M B r)
  note I = Comp_inv[OF Comp.prems(1) Comp.hyps(1,2)]
  have r1: "infer_res As E (TEnv (Env fmempty \<rho>)) (finsert (Inr \<rho>) V) \<theta>\<^sub>1 V\<^sub>1"
    using Comp.IH(1)[OF I(1) refl] .
  from Comp.prems(2) obtain \<theta>\<^sub>2 where r: "r = Some (\<theta>\<^sub>2, V')" and \<theta>: "\<theta> = \<theta>\<^sub>1 \<circ>\<^sub>s \<theta>\<^sub>2"
    by (rule map_option_scompE)
  have r2: "infer_res (comp_qvars As E \<theta>\<^sub>1 \<rho>) (snd \<theta>\<^sub>1 \<rho>) (tsubst \<theta>\<^sub>1 B) V\<^sub>1 \<theta>\<^sub>2 V'"
    using Comp.IH(2)[OF I(2)[OF r1] r] .
  show ?case unfolding \<theta> by (rule I(3)[OF r1 r2])
next
  case (Extn \<alpha> V \<gamma> \<rho> x As E M \<theta>\<^sub>1 V\<^sub>1 N \<theta>\<^sub>2 V\<^sub>2 A r)
  note I = Extn_inv[OF Extn.prems(1) Extn.hyps(1-5)]
  have r1: "infer_res As E (TVar \<alpha>) (finsert (Inl \<alpha>) (finsert (Inl \<gamma>) (finsert (Inr \<rho>) V))) \<theta>\<^sub>1 V\<^sub>1"
    using Extn.IH(1)[OF I(1) refl] .
  have r2: "infer_res As (esubst \<theta>\<^sub>1 E) (TEnv (\<lbrace>x : TVar \<gamma>\<rbrace> Env fmempty \<rho>)) V\<^sub>1 \<theta>\<^sub>2 V\<^sub>2"
    using Extn.IH(2)[OF I(2)[OF r1] refl] .
  from Extn.prems(2) obtain \<theta>\<^sub>3 where r: "r = Some (\<theta>\<^sub>3, V')" and \<theta>: "\<theta> = \<theta>\<^sub>1 \<circ>\<^sub>s \<theta>\<^sub>2 \<circ>\<^sub>s \<theta>\<^sub>3"
    by (rule map_option_scompE)
  have u: "unify (tsubst \<theta>\<^sub>2 (tsubst \<theta>\<^sub>1 A)) (TEnv (\<lbrace>x : tsubst \<theta>\<^sub>2 (fst \<theta>\<^sub>1 \<alpha>)\<rbrace> snd \<theta>\<^sub>2 \<rho>)) V\<^sub>2
      (Some (\<theta>\<^sub>3, V'))"
    using Extn.hyps(8) r by simp
  have v: "valid_ty (tsubst \<theta>\<^sub>2 (tsubst \<theta>\<^sub>1 A))" "valid_ty (TEnv (\<lbrace>x : tsubst \<theta>\<^sub>2 (fst \<theta>\<^sub>1 \<alpha>)\<rbrace> snd \<theta>\<^sub>2 \<rho>))"
    and f: "ftv (tsubst \<theta>\<^sub>2 (tsubst \<theta>\<^sub>1 A)) \<union> ftv (TEnv (\<lbrace>x : tsubst \<theta>\<^sub>2 (fst \<theta>\<^sub>1 \<alpha>)\<rbrace> snd \<theta>\<^sub>2 \<rho>)) \<subseteq>
      fset V\<^sub>2"
    using I(3)[OF r1 r2] by blast+
  have "res_on (ftv (tsubst \<theta>\<^sub>2 (tsubst \<theta>\<^sub>1 A)) \<union> ftv (TEnv (\<lbrace>x : tsubst \<theta>\<^sub>2 (fst \<theta>\<^sub>1 \<alpha>)\<rbrace> snd \<theta>\<^sub>2 \<rho>)))
      V\<^sub>2 \<theta>\<^sub>3 V'"
    using v f u by (rule unify_res_on)
  then show ?case unfolding \<theta> by (rule I(4)[OF r1 r2])
qed simp_all

theorem Lemma_9:
  assumes "infer As E M A V (Some (\<theta>, V'))" and inv: "infer_inv As E A V"
  shows "svar \<theta> \<subseteq> (ftv_env E - Inl ` fset As) \<union> ftv A \<union> (fset V' - fset V)"
    and "fset V \<subseteq> fset V'" and "svar \<theta> \<subseteq> fset V'" and "valid_subst \<theta>"
    and "ssubst_env \<theta> (sforall_set As E) = sforall_set As (esubst \<theta> E)"
proof -
  have r: "infer_res As E A V \<theta> V'" using assms(1) inv refl by (rule infer_res_Some)
  then show "svar \<theta> \<subseteq> (ftv_env E - Inl ` fset As) \<union> ftv A \<union> (fset V' - fset V)"
    and "fset V \<subseteq> fset V'" and "svar \<theta> \<subseteq> fset V'" and "valid_subst \<theta>"
    by (simp_all add: infer_res_def res_on_def)
  have As: "\<forall>\<alpha> \<in> fset As. Inl \<alpha> \<notin> svar \<theta>" using r inv by (rule infer_res_As)
  show "ssubst_env \<theta> (sforall_set As E) = sforall_set As (esubst \<theta> E)"
    using As by (rule ssubst_sforall_set)
qed

subsection \<open>Theorem 6: termination\<close>

text \<open>Fresh variables outside a finite used set: three different type variables, and an
  injective renaming of the quantified ones.  Fresh environment type variables with given
  prohibited variables are \<open>fresh_evar\<close> of the base session.\<close>

lemma fresh_tvars3:
  obtains \<alpha> \<beta> \<gamma> :: tvar where "Inl \<alpha> |\<notin>| V" "Inl \<beta> |\<notin>| V" "Inl \<gamma> |\<notin>| V"
    "\<alpha> \<noteq> \<beta>" "\<alpha> \<noteq> \<gamma>" "\<beta> \<noteq> \<gamma>"
proof -
  let ?X = "{\<alpha>. Inl \<alpha> \<in> fset V}"
  have fin: "finite ?X" by (rule finite_Inl_vimage) simp
  have f: "Inl (fresh_tvar ?X i) |\<notin>| V" for i using fresh_tvar_notin[OF fin, of i] by simp
  show ?thesis by (rule that[OF f[of 0] f[of 1] f[of 2]]) (simp_all add: fresh_tvar_def)
qed

lemma fresh_renaming:
  obtains h :: "tvar \<Rightarrow> tvar" where "inj_on h (fset As)" and "\<forall>\<alpha> \<in> fset As. Inl (h \<alpha>) |\<notin>| V"
proof -
  let ?X = "{\<alpha>. Inl \<alpha> \<in> fset V}"
  have fin: "finite ?X" by (rule finite_Inl_vimage) simp
  have "inj_on (fresh_tvar ?X) (fset As)" using inj_fresh_tvar by (rule inj_on_subset) simp
  moreover have "\<forall>\<alpha> \<in> fset As. Inl (fresh_tvar ?X \<alpha>) |\<notin>| V" using fresh_tvar_notin[OF fin] by simp
  ultimately show ?thesis by (rule that)
qed

text \<open>Theorem 6 (note G35): the recursion is on the term, and unify terminates (Theorem 3).
  In the relational formulation, a run of \<open>infer\<close> is a finite derivation, each call of
  unify is a finite sequence of transformations, and under the assumptions of Definition 25
  there is a run: \<open>infer\<close> has a result, a pair or failure.\<close>

theorem Theorem_6: "infer_inv As E A V \<Longrightarrow> \<exists>r. infer As E M A V r"
proof (induction M arbitrary: As E A V)
  case (Var x)
  obtain h where h: "inj_on h (fset As)" "\<forall>\<alpha> \<in> fset As. Inl (h \<alpha>) |\<notin>| V" by (rule fresh_renaming)
  obtain \<rho> where \<rho>: "Inr \<rho> |\<notin>| V" "pvar \<rho> = {|x|}" using fresh_evar by blast
  note I = Var_unify_inv[OF Var.prems h(2) \<rho>]
  obtain r where "unify (TEnv (esubst (qsubst (fset As) (\<lambda>\<alpha>. TVar (h \<alpha>))) E)) (TEnv (\<lbrace>x : A\<rbrace> Env fmempty \<rho>))
      (finsert (Inr \<rho>) (V |\<union>| (\<lambda>\<alpha>. Inl (h \<alpha>)) |`| As)) r"
    using Theorem_3(2)[OF I(1-3)] by blast
  then have "infer As E (Var x) A V r" by (rule infer.Var[OF h \<rho>])
  then show ?case by blast
next
  case (Lam x M)
  show ?case
  proof (cases "elookup E x")
    case (Some A\<^sub>0)
    note x0 = this
    obtain \<alpha> \<beta> \<gamma> where fr: "Inl \<alpha> |\<notin>| V" "Inl \<beta> |\<notin>| V" "Inl \<gamma> |\<notin>| V" "\<alpha> \<noteq> \<beta>" "\<alpha> \<noteq> \<gamma>" "\<beta> \<noteq> \<gamma>"
      by (rule fresh_tvars3)
    note I = Lam_inv[OF Lam.prems x0 fr(1) fr(2) fr(4)]
    from Lam.IH[OF I(1)] obtain r1
      where r1: "infer As (\<lbrace>x : TVar \<alpha>\<rbrace> env_drop x E) M (TVar \<beta>) (finsert (Inl \<alpha>) (finsert (Inl \<beta>) V)) r1"
      by blast
    show ?thesis
    proof (cases r1)
      case None
      have "infer As E (Lam x M) A V None" using x0 fr(1,2,4) r1[unfolded None] by (rule infer.LamB_fail)
      then show ?thesis by blast
    next
      case (Some p)
      obtain \<theta>\<^sub>1 V\<^sub>1 where p: "p = (\<theta>\<^sub>1, V\<^sub>1)" by (cases p)
      have r1': "infer As (\<lbrace>x : TVar \<alpha>\<rbrace> env_drop x E) M (TVar \<beta>) (finsert (Inl \<alpha>) (finsert (Inl \<beta>) V))
          (Some (\<theta>\<^sub>1, V\<^sub>1))"
        using r1 Some p by simp
      have res1: "infer_res As (\<lbrace>x : TVar \<alpha>\<rbrace> env_drop x E) (TVar \<beta>) (finsert (Inl \<alpha>) (finsert (Inl \<beta>) V))
          \<theta>\<^sub>1 V\<^sub>1"
        using r1' I(1) refl by (rule infer_res_Some)
      have v: "valid_ty (tsubst \<theta>\<^sub>1 A)" "valid_ty (tsubst \<theta>\<^sub>1 (TVar \<alpha> \<rightarrow> TVar \<beta>))"
        and f: "ftv (tsubst \<theta>\<^sub>1 A) \<union> ftv (tsubst \<theta>\<^sub>1 (TVar \<alpha> \<rightarrow> TVar \<beta>)) \<subseteq> fset V\<^sub>1"
        using I(2)[OF res1] by blast+
      obtain r where u: "unify (tsubst \<theta>\<^sub>1 A) (tsubst \<theta>\<^sub>1 (TVar \<alpha> \<rightarrow> TVar \<beta>)) V\<^sub>1 r"
        using Theorem_3(2)[OF v f] by blast
      have "infer As E (Lam x M) A V (map_option (\<lambda>(\<theta>\<^sub>2, V\<^sub>2). (\<theta>\<^sub>1 \<circ>\<^sub>s \<theta>\<^sub>2, V\<^sub>2)) r)"
        using x0 fr(1,2,4) r1' u by (rule infer.LamB)
      then show ?thesis by blast
    qed
  next
    case None
    note xn = this
    show ?thesis
    proof (cases "x |\<in>| pvar (erow E)")
      case True
      have "infer As E (Lam x M) A V None" using xn True by (rule infer.LamP)
      then show ?thesis by blast
    next
      case False
      obtain \<alpha> \<beta> \<gamma> where fr: "Inl \<alpha> |\<notin>| V" "Inl \<beta> |\<notin>| V" "Inl \<gamma> |\<notin>| V" "\<alpha> \<noteq> \<beta>" "\<alpha> \<noteq> \<gamma>" "\<beta> \<noteq> \<gamma>"
        by (rule fresh_tvars3)
      obtain \<rho> where \<rho>: "Inr \<rho> |\<notin>| V" "pvar \<rho> = finsert x (pvar (erow E))" using fresh_evar by blast
      define \<sigma> where "\<sigma> = esingle (erow E) (\<lbrace>x : TVar \<gamma>\<rbrace> Env fmempty \<rho>)"
      note S = LamU_subst[OF Lam.prems False fr(3) \<rho>, folded \<sigma>_def]
      let ?W = "finsert (Inl \<gamma>) (finsert (Inr \<rho>) V)"
      have \<alpha>W: "Inl \<alpha> |\<notin>| ?W" and \<beta>W: "Inl \<beta> |\<notin>| ?W" using fr by auto
      note I = Lam_inv[OF S(3) S(2) \<alpha>W \<beta>W fr(4)]
      from Lam.IH[OF I(1)] obtain r1
        where r1: "infer As (\<lbrace>x : TVar \<alpha>\<rbrace> env_drop x (esubst \<sigma> E)) M (TVar \<beta>)
          (finsert (Inl \<alpha>) (finsert (Inl \<beta>) ?W)) r1"
        by blast
      show ?thesis
      proof (cases r1)
        case None
        have "infer As E (Lam x M) A V None"
          using xn False fr \<rho> \<sigma>_def r1[unfolded None] by (rule infer.LamU_fail)
        then show ?thesis by blast
      next
        case (Some p)
        obtain \<theta>\<^sub>1 V\<^sub>1 where p: "p = (\<theta>\<^sub>1, V\<^sub>1)" by (cases p)
        have r1': "infer As (\<lbrace>x : TVar \<alpha>\<rbrace> env_drop x (esubst \<sigma> E)) M (TVar \<beta>)
            (finsert (Inl \<alpha>) (finsert (Inl \<beta>) ?W)) (Some (\<theta>\<^sub>1, V\<^sub>1))"
          using r1 Some p by simp
        have res1: "infer_res As (\<lbrace>x : TVar \<alpha>\<rbrace> env_drop x (esubst \<sigma> E)) (TVar \<beta>)
            (finsert (Inl \<alpha>) (finsert (Inl \<beta>) ?W)) \<theta>\<^sub>1 V\<^sub>1"
          using r1' I(1) refl by (rule infer_res_Some)
        have v: "valid_ty (tsubst \<theta>\<^sub>1 (tsubst \<sigma> A))" "valid_ty (tsubst \<theta>\<^sub>1 (TVar \<alpha> \<rightarrow> TVar \<beta>))"
          and f: "ftv (tsubst \<theta>\<^sub>1 (tsubst \<sigma> A)) \<union> ftv (tsubst \<theta>\<^sub>1 (TVar \<alpha> \<rightarrow> TVar \<beta>)) \<subseteq> fset V\<^sub>1"
          using I(2)[OF res1] by blast+
        obtain r where u: "unify (tsubst \<theta>\<^sub>1 (tsubst \<sigma> A)) (tsubst \<theta>\<^sub>1 (TVar \<alpha> \<rightarrow> TVar \<beta>)) V\<^sub>1 r"
          using Theorem_3(2)[OF v f] by blast
        have "infer As E (Lam x M) A V (map_option (\<lambda>(\<theta>\<^sub>2, V\<^sub>2). (\<sigma> \<circ>\<^sub>s \<theta>\<^sub>1 \<circ>\<^sub>s \<theta>\<^sub>2, V\<^sub>2)) r)"
          using xn False fr \<rho> \<sigma>_def r1' u by (rule infer.LamU)
        then show ?thesis by blast
      qed
    qed
  qed
next
  case (App M N)
  obtain \<alpha> \<beta> \<gamma> where fr: "Inl \<alpha> |\<notin>| V" "Inl \<beta> |\<notin>| V" "Inl \<gamma> |\<notin>| V" "\<alpha> \<noteq> \<beta>" "\<alpha> \<noteq> \<gamma>" "\<beta> \<noteq> \<gamma>"
    by (rule fresh_tvars3)
  note I = App_inv[OF App.prems fr(1)]
  from App.IH(1)[OF I(1)] obtain r1 where r1: "infer As E M (TVar \<alpha> \<rightarrow> A) (finsert (Inl \<alpha>) V) r1"
    by blast
  show ?case
  proof (cases r1)
    case None
    have "infer As E (App M N) A V None" using fr(1) r1[unfolded None] by (rule infer.App_fail)
    then show ?thesis by blast
  next
    case (Some p)
    obtain \<theta>\<^sub>1 V\<^sub>1 where p: "p = (\<theta>\<^sub>1, V\<^sub>1)" by (cases p)
    have r1': "infer As E M (TVar \<alpha> \<rightarrow> A) (finsert (Inl \<alpha>) V) (Some (\<theta>\<^sub>1, V\<^sub>1))" using r1 Some p by simp
    have res1: "infer_res As E (TVar \<alpha> \<rightarrow> A) (finsert (Inl \<alpha>) V) \<theta>\<^sub>1 V\<^sub>1"
      using r1' I(1) refl by (rule infer_res_Some)
    from App.IH(2)[OF I(2)[OF res1]] obtain r2 where r2: "infer As (esubst \<theta>\<^sub>1 E) N (fst \<theta>\<^sub>1 \<alpha>) V\<^sub>1 r2"
      by blast
    have "infer As E (App M N) A V (map_option (\<lambda>(\<theta>\<^sub>2, V\<^sub>2). (\<theta>\<^sub>1 \<circ>\<^sub>s \<theta>\<^sub>2, V\<^sub>2)) r2)"
      using fr(1) r1' r2 by (rule infer.App)
    then show ?thesis by blast
  qed
next
  case Id
  obtain h where h: "inj_on h (fset As)" "\<forall>\<alpha> \<in> fset As. Inl (h \<alpha>) |\<notin>| V" by (rule fresh_renaming)
  note I = Id_unify_inv[OF Id.prems h(2)]
  obtain r where "unify (TEnv (esubst (qsubst (fset As) (\<lambda>\<alpha>. TVar (h \<alpha>))) E)) A
      (V |\<union>| (\<lambda>\<alpha>. Inl (h \<alpha>)) |`| As) r"
    using Theorem_3(2)[OF I(1-3)] by blast
  then have "infer As E Id A V r" by (rule infer.Id[OF h])
  then show ?case by blast
next
  case (Extn M x N)
  obtain \<alpha> \<gamma> \<beta> where fr: "Inl \<alpha> |\<notin>| V" "Inl \<gamma> |\<notin>| V" "Inl \<beta> |\<notin>| V" "\<alpha> \<noteq> \<gamma>" "\<alpha> \<noteq> \<beta>" "\<gamma> \<noteq> \<beta>"
    by (rule fresh_tvars3)
  obtain \<rho> where \<rho>: "Inr \<rho> |\<notin>| V" "pvar \<rho> = {|x|}" using fresh_evar by blast
  note I = Extn_inv[OF Extn.prems fr(1) fr(2) fr(4) \<rho>]
  let ?V0 = "finsert (Inl \<alpha>) (finsert (Inl \<gamma>) (finsert (Inr \<rho>) V))"
  from Extn.IH(1)[OF I(1)] obtain r1 where r1: "infer As E M (TVar \<alpha>) ?V0 r1" by blast
  show ?case
  proof (cases r1)
    case None
    have "infer As E (Extn M x N) A V None" using fr(1,2,4) \<rho> r1[unfolded None] by (rule infer.Extn_fail1)
    then show ?thesis by blast
  next
    case (Some p)
    obtain \<theta>\<^sub>1 V\<^sub>1 where p: "p = (\<theta>\<^sub>1, V\<^sub>1)" by (cases p)
    have r1': "infer As E M (TVar \<alpha>) ?V0 (Some (\<theta>\<^sub>1, V\<^sub>1))" using r1 Some p by simp
    have res1: "infer_res As E (TVar \<alpha>) ?V0 \<theta>\<^sub>1 V\<^sub>1" using r1' I(1) refl by (rule infer_res_Some)
    from Extn.IH(2)[OF I(2)[OF res1]] obtain r2
      where r2: "infer As (esubst \<theta>\<^sub>1 E) N (TEnv (\<lbrace>x : TVar \<gamma>\<rbrace> Env fmempty \<rho>)) V\<^sub>1 r2"
      by blast
    show ?thesis
    proof (cases r2)
      case None
      have "infer As E (Extn M x N) A V None"
        using fr(1,2,4) \<rho> r1' r2[unfolded None] by (rule infer.Extn_fail2)
      then show ?thesis by blast
    next
      case (Some q)
      obtain \<theta>\<^sub>2 V\<^sub>2 where q: "q = (\<theta>\<^sub>2, V\<^sub>2)" by (cases q)
      have r2': "infer As (esubst \<theta>\<^sub>1 E) N (TEnv (\<lbrace>x : TVar \<gamma>\<rbrace> Env fmempty \<rho>)) V\<^sub>1 (Some (\<theta>\<^sub>2, V\<^sub>2))"
        using r2 Some q by simp
      have res2: "infer_res As (esubst \<theta>\<^sub>1 E) (TEnv (\<lbrace>x : TVar \<gamma>\<rbrace> Env fmempty \<rho>)) V\<^sub>1 \<theta>\<^sub>2 V\<^sub>2"
        using r2' I(2)[OF res1] refl by (rule infer_res_Some)
      have v: "valid_ty (tsubst \<theta>\<^sub>2 (tsubst \<theta>\<^sub>1 A))"
        "valid_ty (TEnv (\<lbrace>x : tsubst \<theta>\<^sub>2 (fst \<theta>\<^sub>1 \<alpha>)\<rbrace> snd \<theta>\<^sub>2 \<rho>))"
        and f: "ftv (tsubst \<theta>\<^sub>2 (tsubst \<theta>\<^sub>1 A)) \<union> ftv (TEnv (\<lbrace>x : tsubst \<theta>\<^sub>2 (fst \<theta>\<^sub>1 \<alpha>)\<rbrace> snd \<theta>\<^sub>2 \<rho>)) \<subseteq>
          fset V\<^sub>2"
        using I(3)[OF res1 res2] by blast+
      obtain r where u: "unify (tsubst \<theta>\<^sub>2 (tsubst \<theta>\<^sub>1 A)) (TEnv (\<lbrace>x : tsubst \<theta>\<^sub>2 (fst \<theta>\<^sub>1 \<alpha>)\<rbrace> snd \<theta>\<^sub>2 \<rho>))
          V\<^sub>2 r"
        using Theorem_3(2)[OF v f] by blast
      have "infer As E (Extn M x N) A V (map_option (\<lambda>(\<theta>\<^sub>3, V\<^sub>3). (\<theta>\<^sub>1 \<circ>\<^sub>s \<theta>\<^sub>2 \<circ>\<^sub>s \<theta>\<^sub>3, V\<^sub>3)) r)"
        using fr(1,2,4) \<rho> r1' r2' u by (rule infer.Extn)
      then show ?thesis by blast
    qed
  qed
next
  case (Comp M N)
  obtain \<rho> where \<rho>: "Inr \<rho> |\<notin>| V" "pvar \<rho> = {||}" using fresh_evar by blast
  note I = Comp_inv[OF Comp.prems \<rho>]
  from Comp.IH(2)[OF I(1)] obtain r1 where r1: "infer As E N (TEnv (Env fmempty \<rho>)) (finsert (Inr \<rho>) V) r1"
    by blast
  show ?case
  proof (cases r1)
    case None
    have "infer As E (Comp M N) A V None" using \<rho> r1[unfolded None] by (rule infer.Comp_fail)
    then show ?thesis by blast
  next
    case (Some p)
    obtain \<theta>\<^sub>1 V\<^sub>1 where p: "p = (\<theta>\<^sub>1, V\<^sub>1)" by (cases p)
    have r1': "infer As E N (TEnv (Env fmempty \<rho>)) (finsert (Inr \<rho>) V) (Some (\<theta>\<^sub>1, V\<^sub>1))"
      using r1 Some p by simp
    have res1: "infer_res As E (TEnv (Env fmempty \<rho>)) (finsert (Inr \<rho>) V) \<theta>\<^sub>1 V\<^sub>1"
      using r1' I(1) refl by (rule infer_res_Some)
    from Comp.IH(1)[OF I(2)[OF res1]] obtain r2
      where r2: "infer (comp_qvars As E \<theta>\<^sub>1 \<rho>) (snd \<theta>\<^sub>1 \<rho>) M (tsubst \<theta>\<^sub>1 A) V\<^sub>1 r2"
      by blast
    have "infer As E (Comp M N) A V (map_option (\<lambda>(\<theta>\<^sub>2, V\<^sub>2). (\<theta>\<^sub>1 \<circ>\<^sub>s \<theta>\<^sub>2, V\<^sub>2)) r2)"
      using \<rho> r1' r2 by (rule infer.Comp)
    then show ?thesis by blast
  qed
qed

subsection \<open>Facts for Theorem 7\<close>

lemma tsubst_TEnv: "tsubst \<theta> (TEnv E) = TEnv (esubst \<theta> E)"
  and tsubst_TVar': "tsubst \<theta> (TVar \<alpha>) = fst \<theta> \<alpha>"
  by simp_all

lemma sdom_qsubst: "sdom (qsubst Q f) \<subseteq> Inl ` Q"
  by (auto simp: sdom_def qsubst_def split: if_splits)

lemma tsubst_qsubst_idle:
  assumes "\<forall>\<alpha> \<in> Q. Inl \<alpha> \<notin> ftv T"
  shows "tsubst (qsubst Q f) T = T"
  by (rule tsubst_idle) (use sdom_qsubst[of Q f] assms in blast)

text \<open>A substitution that does not touch the quantified variables commutes with their
  instantiation.\<close>

lemma qsubst_scomp_comm:
  assumes Q: "\<forall>\<alpha> \<in> Q. Inl \<alpha> \<notin> svar \<theta>"
  shows "qsubst Q g \<circ>\<^sub>s \<theta> = \<theta> \<circ>\<^sub>s qsubst Q (\<lambda>\<alpha>. tsubst \<theta> (g \<alpha>))"
proof (rule subst_eqI)
  fix v
  let ?f = "\<lambda>\<alpha>. tsubst \<theta> (g \<alpha>)"
  show "vimg (qsubst Q g \<circ>\<^sub>s \<theta>) v = vimg (\<theta> \<circ>\<^sub>s qsubst Q ?f) v"
  proof (cases v)
    case (Inl \<beta>)
    show ?thesis
    proof (cases "\<beta> \<in> Q")
      case True
      then have "Inl \<beta> \<notin> sdom \<theta>" using Q sdom_subset_svar by blast
      then have "fst \<theta> \<beta> = TVar \<beta>" by (simp add: in_sdom_vimg)
      then show ?thesis using Inl True by (simp add: qsubst_def)
    next
      case False
      have "\<forall>\<alpha> \<in> Q. Inl \<alpha> \<notin> ftv (fst \<theta> \<beta>)" using ftv_fst_svar[of \<theta> \<beta>] Q False by auto
      then have "tsubst (qsubst Q ?f) (fst \<theta> \<beta>) = fst \<theta> \<beta>" by (rule tsubst_qsubst_idle)
      then show ?thesis using Inl False by (simp add: qsubst_def)
    qed
  next
    case (Inr \<rho>)
    have "\<forall>\<alpha> \<in> Q. Inl \<alpha> \<notin> ftv (TEnv (snd \<theta> \<rho>))" using ftv_snd_svar[of \<theta> \<rho>] Q by auto
    then have "tsubst (qsubst Q ?f) (TEnv (snd \<theta> \<rho>)) = TEnv (snd \<theta> \<rho>)" by (rule tsubst_qsubst_idle)
    then show ?thesis using Inr by (simp add: qsubst_def)
  qed
qed

text \<open>The renamed context \<open>E[\<alpha>\<^sub>i := \<alpha>'\<^sub>i]\<close> of the cases \<open>x\<close> and \<open>id\<close>, after \<open>\<theta>\<close>, is an instance of
  \<open>(\<forall>\<alpha>\<^sub>1\<dots>\<forall>\<alpha>\<^sub>n.E)\<theta>\<close>.\<close>

lemma rename_inst:
  assumes "\<forall>\<alpha> \<in> fset As. Inl \<alpha> \<notin> svar \<theta>"
  shows "esubst \<theta> (esubst (qsubst (fset As) g) E) =
    sinst_env (\<lambda>\<alpha>. tsubst \<theta> (g \<alpha>)) (sforall_set As (esubst \<theta> E))"
proof -
  have "esubst \<theta> (esubst (qsubst (fset As) g) E) = esubst (qsubst (fset As) g \<circ>\<^sub>s \<theta>) E"
    by (simp add: esubst_scomp)
  also have "\<dots> = esubst (\<theta> \<circ>\<^sub>s qsubst (fset As) (\<lambda>\<alpha>. tsubst \<theta> (g \<alpha>))) E"
    by (simp only: qsubst_scomp_comm[OF assms])
  also have "\<dots> = sinst_env (\<lambda>\<alpha>. tsubst \<theta> (g \<alpha>)) (sforall_set As (esubst \<theta> E))"
    by (simp add: esubst_scomp sinst_env_sforall_set)
  finally show ?thesis .
qed

lemma sdtyping_Var_sinst:
  assumes "valid_senv \<epsilon>" and "\<forall>i. valid_ty (f i)" and "elookup (sinst_env f \<epsilon>) x = Some T"
  shows "\<epsilon> \<triangleright> Var x : T"
proof (cases \<epsilon>)
  case (SE m \<rho>)
  from assms(3) SE obtain \<sigma> where m: "fmlookup m x = Some \<sigma>" and T: "T = sinst f \<sigma>" by auto
  have "SE m \<rho> \<triangleright> Var x : sinst f \<sigma>" by (rule sdtyping.Var[OF m]) (use assms(1,2) SE in simp_all)
  with SE T show ?thesis by simp
qed

lemma sforall_set_ext:
  assumes "sforall_set As E = SE m \<rho>"
  shows "sforall_set As (\<lbrace>x : T\<rbrace> E) =
    SE (fmupd x (sclose_map (\<lambda>\<alpha>. if \<alpha> |\<in>| As then Some \<alpha> else None) (smono T)) m) \<rho>"
  using assms by (cases E) (auto simp: sforall_set_def fmmap_fmupd)

lemma sclose_As_idle:
  assumes "\<forall>\<alpha> \<in> fset As. Inl \<alpha> \<notin> ftv T"
  shows "sclose_map (\<lambda>\<alpha>. if \<alpha> |\<in>| As then Some \<alpha> else None) (smono T) = smono T"
  by (rule sclose_map_idle) (use assms in \<open>auto simp: Ftv_smono\<close>)

lemma svar_scomp_As:
  assumes "\<forall>\<alpha> \<in> fset As. Inl \<alpha> \<notin> svar \<theta>" and "\<forall>\<alpha> \<in> fset As. Inl \<alpha> \<notin> svar \<tau>"
  shows "\<forall>\<alpha> \<in> fset As. Inl \<alpha> \<notin> svar (\<theta> \<circ>\<^sub>s \<tau>)"
  using assms svar_scomp[of \<theta> \<tau>] by blast

text \<open>The case \<open>\<lambda>x.M\<close>, for a context \<open>E\<^sub>0\<close> that binds \<open>x\<close> (Theorem 7, case (2); note G37).\<close>

lemma Lam_sound:
  assumes x: "elookup E\<^sub>0 x = Some A\<^sub>0" and vE: "valid_env E\<^sub>0"
    and v1: "valid_subst \<theta>\<^sub>1" and v2: "valid_subst \<theta>\<^sub>2"
    and As1: "\<forall>\<alpha> \<in> fset As. Inl \<alpha> \<notin> svar \<theta>\<^sub>1" and As2: "\<forall>\<alpha> \<in> fset As. Inl \<alpha> \<notin> svar \<theta>\<^sub>2"
    and \<alpha>As: "\<alpha> \<notin> fset As"
    and IH: "sforall_set As (esubst \<theta>\<^sub>1 (\<lbrace>x : TVar \<alpha>\<rbrace> env_drop x E\<^sub>0)) \<triangleright> M : tsubst \<theta>\<^sub>1 (TVar \<beta>)"
    and u: "tsubst \<theta>\<^sub>2 (tsubst \<theta>\<^sub>1 C\<^sub>0) = tsubst \<theta>\<^sub>2 (tsubst \<theta>\<^sub>1 (TVar \<alpha> \<rightarrow> TVar \<beta>))"
  shows "sforall_set As (esubst (\<theta>\<^sub>1 \<circ>\<^sub>s \<theta>\<^sub>2) E\<^sub>0) \<triangleright> Lam x M : tsubst (\<theta>\<^sub>1 \<circ>\<^sub>s \<theta>\<^sub>2) C\<^sub>0"
proof -
  let ?\<theta> = "\<theta>\<^sub>1 \<circ>\<^sub>s \<theta>\<^sub>2"
  let ?g = "\<lambda>\<alpha>. if \<alpha> |\<in>| As then Some \<alpha> else None"
  have v: "valid_subst ?\<theta>" using v1 v2 by (rule valid_scomp)
  have As: "\<forall>\<alpha> \<in> fset As. Inl \<alpha> \<notin> svar ?\<theta>" using As1 As2 by (rule svar_scomp_As)
  have "x |\<in>| edom E\<^sub>0" using x by (cases E\<^sub>0) (auto intro: fmdomI)
  with vE have xp: "x |\<in>| pvar (erow E\<^sub>0)" by (rule edom_pvar)
  have vA0: "valid_ty A\<^sub>0" using vE x by (cases E\<^sub>0) auto
  have xp': "x |\<in>| pvar (erow (env_drop x E\<^sub>0))" using xp by simp
  have e2: "ssubst_env \<theta>\<^sub>2 (sforall_set As (esubst \<theta>\<^sub>1 (\<lbrace>x : TVar \<alpha>\<rbrace> env_drop x E\<^sub>0))) =
      sforall_set As (esubst \<theta>\<^sub>2 (esubst \<theta>\<^sub>1 (\<lbrace>x : TVar \<alpha>\<rbrace> env_drop x E\<^sub>0)))"
    using As2 by (rule ssubst_sforall_set)
  from Lemma_8[OF IH v2]
  have M: "sforall_set As (esubst ?\<theta> (\<lbrace>x : TVar \<alpha>\<rbrace> env_drop x E\<^sub>0)) \<triangleright> M : tsubst ?\<theta> (TVar \<beta>)"
    by (simp only: e2 esubst_scomp tsubst_scomp)
  have ext1: "esubst ?\<theta> (\<lbrace>x : TVar \<alpha>\<rbrace> env_drop x E\<^sub>0) = \<lbrace>x : tsubst ?\<theta> (TVar \<alpha>)\<rbrace> esubst ?\<theta> (env_drop x E\<^sub>0)"
    using v xp' by (rule esubst_ext)
  obtain m \<rho> where F: "sforall_set As (esubst ?\<theta> (env_drop x E\<^sub>0)) = SE m \<rho>"
    by (cases "sforall_set As (esubst ?\<theta> (env_drop x E\<^sub>0))")
  have \<alpha>i: "\<forall>\<gamma> \<in> fset As. Inl \<gamma> \<notin> ftv (tsubst ?\<theta> (TVar \<alpha>))"
    using ftv_fst_svar[of ?\<theta> \<alpha>] As \<alpha>As by auto
  have eqM: "sforall_set As (esubst ?\<theta> (\<lbrace>x : TVar \<alpha>\<rbrace> env_drop x E\<^sub>0)) =
      SE (fmupd x (smono (tsubst ?\<theta> (TVar \<alpha>))) m) \<rho>"
    by (simp only: ext1 sforall_set_ext[OF F] sclose_As_idle[OF \<alpha>i])
  have M': "SE (fmupd x (smono (tsubst ?\<theta> (TVar \<alpha>))) m) \<rho> \<triangleright> M : tsubst ?\<theta> (TVar \<beta>)"
    using M by (simp only: eqM)
  let ?c = "sclose_map ?g (smono (tsubst ?\<theta> A\<^sub>0))"
  have vc: "valid_sty ?c" using v vA0 by (simp add: valid_tsubst)
  have L: "SE (fmupd x ?c m) \<rho> \<triangleright> Lam x M : tsubst ?\<theta> (TVar \<alpha>) \<rightarrow> tsubst ?\<theta> (TVar \<beta>)"
    using M' vc by (rule sdtyping.Lam)
  have "esubst ?\<theta> E\<^sub>0 = esubst ?\<theta> (\<lbrace>x : A\<^sub>0\<rbrace> env_drop x E\<^sub>0)" using x by (simp add: env_ext_drop)
  also have "\<dots> = \<lbrace>x : tsubst ?\<theta> A\<^sub>0\<rbrace> esubst ?\<theta> (env_drop x E\<^sub>0)" using v xp' by (rule esubst_ext)
  finally have eqE: "sforall_set As (esubst ?\<theta> E\<^sub>0) = SE (fmupd x ?c m) \<rho>"
    by (simp only: sforall_set_ext[OF F])
  have eqC: "tsubst ?\<theta> C\<^sub>0 = tsubst ?\<theta> (TVar \<alpha>) \<rightarrow> tsubst ?\<theta> (TVar \<beta>)"
    using u by (simp add: tsubst_scomp)
  show ?thesis using L by (simp only: eqE eqC)
qed

text \<open>The case \<open>M \<circ> N\<close> (Theorem 7, case (5)): the type variables quantified by the second
  call are quantified by the closure of the context after both calls.\<close>

lemma clos_vars_esubst:
  assumes v: "valid_subst \<theta>" and vH: "valid_env H" and \<beta>Q: "\<beta> \<in> clos_vars H F"
    and \<beta>\<theta>: "Inl \<beta> \<notin> svar \<theta>" and \<beta>F: "\<beta> \<notin> F'"
  shows "\<beta> \<in> clos_vars (esubst \<theta> H) F'"
proof -
  from \<beta>Q have "\<exists>!y. \<exists>A. elookup H y = Some A \<and> Inl \<beta> \<in> ftv A" by (simp add: clos_vars_def)
  then obtain y0 A0 where y0: "elookup H y0 = Some A0" "Inl \<beta> \<in> ftv A0"
    and uniq: "\<And>y A. elookup H y = Some A \<Longrightarrow> Inl \<beta> \<in> ftv A \<Longrightarrow> y = y0"
    by blast
  have \<beta>dom: "Inl \<beta> \<notin> sdom \<theta>" using \<beta>\<theta> sdom_subset_svar by blast
  then have v\<beta>: "vimg \<theta> (Inl \<beta>) = TVar \<beta>" by (simp add: in_sdom_vimg)
  have vA0: "valid_ty A0" using vH y0(1) by (cases H) auto
  have e0: "elookup (esubst \<theta> H) y0 = Some (tsubst \<theta> A0)" using v vH y0(1) by (rule elookup_esubst_valid)
  have "ftv (vimg \<theta> (Inl \<beta>)) \<subseteq> ftv (tsubst \<theta> A0)" using v vA0 y0(2) by (rule ftv_vimg_tsubst)
  with v\<beta> have b0: "Inl \<beta> \<in> ftv (tsubst \<theta> A0)" by simp
  have "\<exists>!y. \<exists>A. elookup (esubst \<theta> H) y = Some A \<and> Inl \<beta> \<in> ftv A"
  proof (rule ex1I[of _ y0])
    show "\<exists>A. elookup (esubst \<theta> H) y0 = Some A \<and> Inl \<beta> \<in> ftv A" using e0 b0 by blast
  next
    fix y
    assume "\<exists>A. elookup (esubst \<theta> H) y = Some A \<and> Inl \<beta> \<in> ftv A"
    then obtain A where yA: "elookup (esubst \<theta> H) y = Some A" and \<beta>A: "Inl \<beta> \<in> ftv A" by blast
    show "y = y0"
    proof (cases "y |\<in>| edom (snd \<theta> (erow H))")
      case True
      then have yr: "elookup (snd \<theta> (erow H)) y = Some A" using yA by (simp add: elookup_esubst)
      obtain n \<sigma> where n: "snd \<theta> (erow H) = Env n \<sigma>" by (cases "snd \<theta> (erow H)")
      have "Inl \<beta> \<in> ftv_env (Env n \<sigma>)" using yr n \<beta>A by (auto simp: ftv_env_iff)
      with n have \<beta>r: "Inl \<beta> \<in> ftv (vimg \<theta> (Inr (erow H)))" by simp
      have "Inr (erow H) \<in> sdom \<theta>"
      proof (rule ccontr)
        assume "Inr (erow H) \<notin> sdom \<theta>"
        then have "vimg \<theta> (Inr (erow H)) = var_ty (Inr (erow H))" by (simp add: in_sdom_vimg)
        with \<beta>r show False by simp
      qed
      then have "ftv (vimg \<theta> (Inr (erow H))) \<subseteq> svar \<theta>" by (rule ftv_vimg_subset_svar)
      with \<beta>r \<beta>\<theta> show ?thesis by blast
    next
      case False
      then obtain A' where A': "elookup H y = Some A'" and AA': "A = tsubst \<theta> A'"
        using yA by (auto simp: elookup_esubst)
      from \<beta>A AA' obtain w where w: "w \<in> ftv A'" and \<beta>w: "Inl \<beta> \<in> ftv (vimg \<theta> w)"
        using ftv_tsubst by blast
      show ?thesis
      proof (cases "w \<in> sdom \<theta>")
        case True
        then have "ftv (vimg \<theta> w) \<subseteq> svar \<theta>" by (rule ftv_vimg_subset_svar)
        with \<beta>w \<beta>\<theta> show ?thesis by blast
      next
        case False
        then have "vimg \<theta> w = var_ty w" by (simp add: in_sdom_vimg)
        with \<beta>w have "w = Inl \<beta>" by simp
        with w have "Inl \<beta> \<in> ftv A'" by simp
        with A' show ?thesis by (rule uniq)
      qed
    qed
  qed
  with \<beta>F show ?thesis by (simp add: clos_vars_def)
qed

lemma sforall_set_mono:
  assumes "fset As \<subseteq> fset Bs"
  shows "sforall_set Bs H \<preceq>\<^sub>e sforall_set As H"
  unfolding gen_inst_env_iff
proof
  fix E
  assume "E \<in> sinsts_env (sforall_set As H)"
  then obtain f where f: "\<forall>i. valid_ty (f i)" and E: "E = sinst_env f (sforall_set As H)"
    by (auto simp: sinsts_env_def)
  let ?f' = "\<lambda>\<alpha>. if \<alpha> \<in> fset As then f \<alpha> else TVar \<alpha>"
  have "qsubst (fset Bs) ?f' = qsubst (fset As) f"
    using assms by (auto simp: qsubst_def fun_eq_iff)
  then have "sinst_env ?f' (sforall_set Bs H) = E" by (simp add: E sinst_env_sforall_set)
  moreover have "\<forall>i. valid_ty (?f' i)" using f by simp
  ultimately show "E \<in> sinsts_env (sforall_set Bs H)" by (auto simp: sinsts_env_def)
qed

subsection \<open>Theorem 7: soundness\<close>

text \<open>Theorem 7 (note G37): under the assumptions of Definition 25, an output \<open>(\<theta>, V')\<close> of
  \<open>infer({\<alpha>\<^sub>1, \<dots>, \<alpha>\<^sub>n}, E, M, A, V)\<close> gives \<open>(\<forall>\<alpha>\<^sub>1\<dots>\<forall>\<alpha>\<^sub>n.E)\<theta> \<triangleright> M : A\<theta>\<close>.  By Lemma 9 the context is
  \<open>\<forall>\<alpha>\<^sub>1\<dots>\<forall>\<alpha>\<^sub>n.(E\<theta>)\<close>, and the proof is by induction on the derivation of \<open>infer\<close>, with Lemma 8 for
  the later substitutions.\<close>

lemma infer_sound:
  "infer As E M A V r \<Longrightarrow> infer_inv As E A V \<Longrightarrow> r = Some (\<theta>, V') \<Longrightarrow>
    sforall_set As (esubst \<theta> E) \<triangleright> M : tsubst \<theta> A"
proof (induction arbitrary: \<theta> V' rule: infer.induct)
  case (Var h As V \<rho> x E A r)
  have der: "infer As E (Var x) A V r" using Var.hyps by (rule infer.Var)
  have res: "infer_res As E A V \<theta> V'" using der Var.prems by (rule infer_res_Some)
  have As: "\<forall>\<alpha> \<in> fset As. Inl \<alpha> \<notin> svar \<theta>" using res Var.prems(1) by (rule infer_res_As)
  have v: "valid_subst \<theta>" using res by (simp add: infer_res_def res_on_def)
  have vE: "valid_env E" using Var.prems(1) by (simp add: infer_inv_def)
  have u: "unify (TEnv (esubst (qsubst (fset As) (\<lambda>\<alpha>. TVar (h \<alpha>))) E)) (TEnv (\<lbrace>x : A\<rbrace> Env fmempty \<rho>))
      (finsert (Inr \<rho>) (V |\<union>| (\<lambda>\<alpha>. Inl (h \<alpha>)) |`| As)) (Some (\<theta>, V'))"
    using Var.hyps(5) Var.prems(2) by simp
  have eq: "esubst \<theta> (esubst (qsubst (fset As) (\<lambda>\<alpha>. TVar (h \<alpha>))) E) =
      esubst \<theta> (\<lbrace>x : A\<rbrace> Env fmempty \<rho>)"
    using Theorem_4(1)[OF u] by simp
  have xp: "x |\<in>| pvar (erow (Env fmempty \<rho>))" using Var.hyps(4) by simp
  have "sinst_env (\<lambda>\<alpha>. tsubst \<theta> (TVar (h \<alpha>))) (sforall_set As (esubst \<theta> E)) =
      esubst \<theta> (esubst (qsubst (fset As) (\<lambda>\<alpha>. TVar (h \<alpha>))) E)"
    by (rule rename_inst[OF As, symmetric])
  also have "\<dots> = esubst \<theta> (\<lbrace>x : A\<rbrace> Env fmempty \<rho>)" by (rule eq)
  also have "\<dots> = \<lbrace>x : tsubst \<theta> A\<rbrace> esubst \<theta> (Env fmempty \<rho>)" using v xp by (rule esubst_ext)
  finally have lk: "elookup (sinst_env (\<lambda>\<alpha>. tsubst \<theta> (TVar (h \<alpha>))) (sforall_set As (esubst \<theta> E))) x =
      Some (tsubst \<theta> A)"
    by simp
  have vs: "valid_senv (sforall_set As (esubst \<theta> E))" using v vE by (simp add: valid_esubst)
  have vf: "\<forall>i. valid_ty (tsubst \<theta> (TVar (h i)))" using v by (simp add: valid_substD(1))
  show ?case using vs vf lk by (rule sdtyping_Var_sinst)
next
  case (App \<alpha> V As E M B \<theta>\<^sub>1 V\<^sub>1 N r)
  note I = App_inv[OF App.prems(1) App.hyps(1)]
  have r1: "infer_res As E (TVar \<alpha> \<rightarrow> B) (finsert (Inl \<alpha>) V) \<theta>\<^sub>1 V\<^sub>1"
    using App.hyps(2) I(1) refl by (rule infer_res_Some)
  from App.prems(2) obtain \<theta>\<^sub>2 where r: "r = Some (\<theta>\<^sub>2, V')" and \<theta>: "\<theta> = \<theta>\<^sub>1 \<circ>\<^sub>s \<theta>\<^sub>2"
    by (rule map_option_scompE)
  have r2: "infer_res As (esubst \<theta>\<^sub>1 E) (fst \<theta>\<^sub>1 \<alpha>) V\<^sub>1 \<theta>\<^sub>2 V'"
    using App.hyps(3) I(2)[OF r1] r by (rule infer_res_Some)
  have v2: "valid_subst \<theta>\<^sub>2" using r2 by (simp add: infer_res_def res_on_def)
  have As2: "\<forall>\<alpha> \<in> fset As. Inl \<alpha> \<notin> svar \<theta>\<^sub>2" using r2 I(2)[OF r1] by (rule infer_res_As)
  have IH1: "sforall_set As (esubst \<theta>\<^sub>1 E) \<triangleright> M : tsubst \<theta>\<^sub>1 (TVar \<alpha> \<rightarrow> B)"
    using App.IH(1)[OF I(1) refl] .
  have IH2: "sforall_set As (esubst \<theta>\<^sub>2 (esubst \<theta>\<^sub>1 E)) \<triangleright> N : tsubst \<theta>\<^sub>2 (fst \<theta>\<^sub>1 \<alpha>)"
    using App.IH(2)[OF I(2)[OF r1] r] .
  have e: "ssubst_env \<theta>\<^sub>2 (sforall_set As (esubst \<theta>\<^sub>1 E)) = sforall_set As (esubst \<theta>\<^sub>2 (esubst \<theta>\<^sub>1 E))"
    using As2 by (rule ssubst_sforall_set)
  from Lemma_8[OF IH1 v2]
  have "sforall_set As (esubst \<theta>\<^sub>2 (esubst \<theta>\<^sub>1 E)) \<triangleright> M : tsubst \<theta>\<^sub>2 (fst \<theta>\<^sub>1 \<alpha>) \<rightarrow> tsubst \<theta>\<^sub>2 (tsubst \<theta>\<^sub>1 B)"
    by (simp only: e tsubst.simps)
  from this IH2 have "sforall_set As (esubst \<theta>\<^sub>2 (esubst \<theta>\<^sub>1 E)) \<triangleright> App M N : tsubst \<theta>\<^sub>2 (tsubst \<theta>\<^sub>1 B)"
    by (rule sdtyping.App)
  then show ?case unfolding \<theta> by (simp only: esubst_scomp tsubst_scomp)
next
  case (LamB E x A\<^sub>0 \<alpha> V \<beta> As M \<theta>\<^sub>1 V\<^sub>1 C r)
  note I = Lam_inv[OF LamB.prems(1) LamB.hyps(1-4)]
  have r1: "infer_res As (\<lbrace>x : TVar \<alpha>\<rbrace> env_drop x E) (TVar \<beta>) (finsert (Inl \<alpha>) (finsert (Inl \<beta>) V))
      \<theta>\<^sub>1 V\<^sub>1"
    using LamB.hyps(5) I(1) refl by (rule infer_res_Some)
  from LamB.prems(2) obtain \<theta>\<^sub>2 where r: "r = Some (\<theta>\<^sub>2, V')" and \<theta>: "\<theta> = \<theta>\<^sub>1 \<circ>\<^sub>s \<theta>\<^sub>2"
    by (rule map_option_scompE)
  have u: "unify (tsubst \<theta>\<^sub>1 C) (tsubst \<theta>\<^sub>1 (TVar \<alpha> \<rightarrow> TVar \<beta>)) V\<^sub>1 (Some (\<theta>\<^sub>2, V'))"
    using LamB.hyps(6) r by simp
  have vf: "valid_ty (tsubst \<theta>\<^sub>1 C)" "valid_ty (tsubst \<theta>\<^sub>1 (TVar \<alpha> \<rightarrow> TVar \<beta>))"
    "ftv (tsubst \<theta>\<^sub>1 C) \<union> ftv (tsubst \<theta>\<^sub>1 (TVar \<alpha> \<rightarrow> TVar \<beta>)) \<subseteq> fset V\<^sub>1"
    using I(2)[OF r1] by blast+
  have ru: "res_on (ftv (tsubst \<theta>\<^sub>1 C) \<union> ftv (tsubst \<theta>\<^sub>1 (TVar \<alpha> \<rightarrow> TVar \<beta>))) V\<^sub>1 \<theta>\<^sub>2 V'"
    using vf u by (rule unify_res_on)
  have inv1: "infer_inv As (\<lbrace>x : TVar \<alpha>\<rbrace> env_drop x E) (TVar \<beta>) (finsert (Inl \<alpha>) (finsert (Inl \<beta>) V))"
    by (rule I(1))
  have As1: "\<forall>\<gamma> \<in> fset As. Inl \<gamma> \<notin> svar \<theta>\<^sub>1" using r1 inv1 by (rule infer_res_As)
  have AsV: "Inl ` fset As \<subseteq> fset V" and AsC: "\<forall>\<gamma> \<in> fset As. Inl \<gamma> \<notin> ftv C"
    using LamB.prems(1) by (simp_all add: infer_inv_def)
  have VV1: "fset V \<subseteq> fset V\<^sub>1" and s1V: "svar \<theta>\<^sub>1 \<subseteq> fset V\<^sub>1"
    using r1 by (auto simp: infer_res_def res_on_def)
  have \<alpha>As: "\<alpha> \<notin> fset As" and \<beta>As: "\<beta> \<notin> fset As" using LamB.hyps(2,3) AsV by auto
  have As2: "\<forall>\<gamma> \<in> fset As. Inl \<gamma> \<notin> svar \<theta>\<^sub>2"
  proof (rule res_on_As[OF ru])
    show "Inl ` fset As \<subseteq> fset V\<^sub>1" using AsV VV1 by blast
    have "ftv (tsubst \<theta>\<^sub>1 C) \<subseteq> ftv C \<union> svar \<theta>\<^sub>1" by (rule ftv_tsubst_svar)
    moreover have "ftv (tsubst \<theta>\<^sub>1 (TVar \<alpha> \<rightarrow> TVar \<beta>)) \<subseteq> ftv (TVar \<alpha> \<rightarrow> TVar \<beta>) \<union> svar \<theta>\<^sub>1"
      by (rule ftv_tsubst_svar)
    ultimately show "\<forall>\<gamma> \<in> fset As. Inl \<gamma> \<notin> ftv (tsubst \<theta>\<^sub>1 C) \<union> ftv (tsubst \<theta>\<^sub>1 (TVar \<alpha> \<rightarrow> TVar \<beta>))"
      using AsC As1 \<alpha>As \<beta>As by auto
  qed
  have v1: "valid_subst \<theta>\<^sub>1" using r1 by (simp add: infer_res_def res_on_def)
  have v2: "valid_subst \<theta>\<^sub>2" using ru by (simp add: res_on_def)
  have vE: "valid_env E" using LamB.prems(1) by (simp add: infer_inv_def)
  have IH: "sforall_set As (esubst \<theta>\<^sub>1 (\<lbrace>x : TVar \<alpha>\<rbrace> env_drop x E)) \<triangleright> M : tsubst \<theta>\<^sub>1 (TVar \<beta>)"
    using LamB.IH[OF I(1) refl] .
  have eq: "tsubst \<theta>\<^sub>2 (tsubst \<theta>\<^sub>1 C) = tsubst \<theta>\<^sub>2 (tsubst \<theta>\<^sub>1 (TVar \<alpha> \<rightarrow> TVar \<beta>))"
    using Theorem_4(1)[OF u] .
  show ?case unfolding \<theta>
    using LamB.hyps(1) vE v1 v2 As1 As2 \<alpha>As IH eq by (rule Lam_sound)
next
  case (LamU E x \<alpha> V \<beta> \<gamma> \<rho> \<sigma> As M \<theta>\<^sub>1 V\<^sub>1 C r)
  note S = LamU_subst[OF LamU.prems(1) LamU.hyps(2) LamU.hyps(5) LamU.hyps(9) LamU.hyps(10),
      folded LamU.hyps(11)]
  let ?W = "finsert (Inl \<gamma>) (finsert (Inr \<rho>) V)"
  have \<alpha>W: "Inl \<alpha> |\<notin>| ?W" and \<beta>W: "Inl \<beta> |\<notin>| ?W" using LamU.hyps(3,4,7,8) by auto
  note I = Lam_inv[OF S(3) S(2) \<alpha>W \<beta>W LamU.hyps(6)]
  have r1: "infer_res As (\<lbrace>x : TVar \<alpha>\<rbrace> env_drop x (esubst \<sigma> E)) (TVar \<beta>)
      (finsert (Inl \<alpha>) (finsert (Inl \<beta>) ?W)) \<theta>\<^sub>1 V\<^sub>1"
    using LamU.hyps(12) I(1) refl by (rule infer_res_Some)
  from LamU.prems(2) obtain \<theta>\<^sub>2 where r: "r = Some (\<theta>\<^sub>2, V')" and \<theta>: "\<theta> = \<sigma> \<circ>\<^sub>s \<theta>\<^sub>1 \<circ>\<^sub>s \<theta>\<^sub>2"
    by (rule map_option_scompE)
  have u: "unify (tsubst \<theta>\<^sub>1 (tsubst \<sigma> C)) (tsubst \<theta>\<^sub>1 (TVar \<alpha> \<rightarrow> TVar \<beta>)) V\<^sub>1 (Some (\<theta>\<^sub>2, V'))"
    using LamU.hyps(13) r by simp
  have vf: "valid_ty (tsubst \<theta>\<^sub>1 (tsubst \<sigma> C))" "valid_ty (tsubst \<theta>\<^sub>1 (TVar \<alpha> \<rightarrow> TVar \<beta>))"
    "ftv (tsubst \<theta>\<^sub>1 (tsubst \<sigma> C)) \<union> ftv (tsubst \<theta>\<^sub>1 (TVar \<alpha> \<rightarrow> TVar \<beta>)) \<subseteq> fset V\<^sub>1"
    using I(2)[OF r1] by blast+
  have ru: "res_on (ftv (tsubst \<theta>\<^sub>1 (tsubst \<sigma> C)) \<union> ftv (tsubst \<theta>\<^sub>1 (TVar \<alpha> \<rightarrow> TVar \<beta>))) V\<^sub>1 \<theta>\<^sub>2 V'"
    using vf u by (rule unify_res_on)
  have As1: "\<forall>\<delta> \<in> fset As. Inl \<delta> \<notin> svar \<theta>\<^sub>1" using r1 I(1) by (rule infer_res_As)
  have inv0: "infer_inv As (esubst \<sigma> E) (tsubst \<sigma> C) ?W" by (rule S(3))
  have AsV: "Inl ` fset As \<subseteq> fset ?W" and AsC: "\<forall>\<delta> \<in> fset As. Inl \<delta> \<notin> ftv (tsubst \<sigma> C)"
    using inv0 by (simp_all add: infer_inv_def)
  have VV1: "fset ?W \<subseteq> fset V\<^sub>1" using r1 by (auto simp: infer_res_def res_on_def)
  have \<alpha>As: "\<alpha> \<notin> fset As" and \<beta>As: "\<beta> \<notin> fset As" using \<alpha>W \<beta>W AsV by auto
  have As2: "\<forall>\<delta> \<in> fset As. Inl \<delta> \<notin> svar \<theta>\<^sub>2"
  proof (rule res_on_As[OF ru])
    show "Inl ` fset As \<subseteq> fset V\<^sub>1" using AsV VV1 by blast
    have "ftv (tsubst \<theta>\<^sub>1 (tsubst \<sigma> C)) \<subseteq> ftv (tsubst \<sigma> C) \<union> svar \<theta>\<^sub>1" by (rule ftv_tsubst_svar)
    moreover have "ftv (tsubst \<theta>\<^sub>1 (TVar \<alpha> \<rightarrow> TVar \<beta>)) \<subseteq> ftv (TVar \<alpha> \<rightarrow> TVar \<beta>) \<union> svar \<theta>\<^sub>1"
      by (rule ftv_tsubst_svar)
    ultimately show "\<forall>\<delta> \<in> fset As. Inl \<delta> \<notin> ftv (tsubst \<theta>\<^sub>1 (tsubst \<sigma> C)) \<union>
        ftv (tsubst \<theta>\<^sub>1 (TVar \<alpha> \<rightarrow> TVar \<beta>))"
      using AsC As1 \<alpha>As \<beta>As by auto
  qed
  have v1: "valid_subst \<theta>\<^sub>1" using r1 by (simp add: infer_res_def res_on_def)
  have v2: "valid_subst \<theta>\<^sub>2" using ru by (simp add: res_on_def)
  have vE: "valid_env (esubst \<sigma> E)" using inv0 by (simp add: infer_inv_def)
  have IH: "sforall_set As (esubst \<theta>\<^sub>1 (\<lbrace>x : TVar \<alpha>\<rbrace> env_drop x (esubst \<sigma> E))) \<triangleright> M : tsubst \<theta>\<^sub>1 (TVar \<beta>)"
    using LamU.IH[OF I(1) refl] .
  have eq: "tsubst \<theta>\<^sub>2 (tsubst \<theta>\<^sub>1 (tsubst \<sigma> C)) = tsubst \<theta>\<^sub>2 (tsubst \<theta>\<^sub>1 (TVar \<alpha> \<rightarrow> TVar \<beta>))"
    using Theorem_4(1)[OF u] .
  have "sforall_set As (esubst (\<theta>\<^sub>1 \<circ>\<^sub>s \<theta>\<^sub>2) (esubst \<sigma> E)) \<triangleright> Lam x M : tsubst (\<theta>\<^sub>1 \<circ>\<^sub>s \<theta>\<^sub>2) (tsubst \<sigma> C)"
    using S(2) vE v1 v2 As1 As2 \<alpha>As IH eq by (rule Lam_sound)
  then show ?case unfolding \<theta> by (simp only: esubst_scomp tsubst_scomp)
next
  case (Id h As V E A r)
  have der: "infer As E Id A V r" using Id.hyps by (rule infer.Id)
  have res: "infer_res As E A V \<theta> V'" using der Id.prems by (rule infer_res_Some)
  have As: "\<forall>\<alpha> \<in> fset As. Inl \<alpha> \<notin> svar \<theta>" using res Id.prems(1) by (rule infer_res_As)
  have v: "valid_subst \<theta>" using res by (simp add: infer_res_def res_on_def)
  have vE: "valid_env E" using Id.prems(1) by (simp add: infer_inv_def)
  have u: "unify (TEnv (esubst (qsubst (fset As) (\<lambda>\<alpha>. TVar (h \<alpha>))) E)) A
      (V |\<union>| (\<lambda>\<alpha>. Inl (h \<alpha>)) |`| As) (Some (\<theta>, V'))"
    using Id.hyps(3) Id.prems(2) by simp
  have "TEnv (esubst \<theta> (esubst (qsubst (fset As) (\<lambda>\<alpha>. TVar (h \<alpha>))) E)) = tsubst \<theta> A"
    using Theorem_4(1)[OF u] by simp
  then have eq: "tsubst \<theta> A = TEnv (sinst_env (\<lambda>\<alpha>. tsubst \<theta> (TVar (h \<alpha>))) (sforall_set As (esubst \<theta> E)))"
    by (simp only: rename_inst[OF As])
  have "sforall_set As (esubst \<theta> E) \<triangleright> Id :
      TEnv (sinst_env (\<lambda>\<alpha>. tsubst \<theta> (TVar (h \<alpha>))) (sforall_set As (esubst \<theta> E)))"
    by (rule sdtyping.Id) (use v vE in \<open>simp_all add: valid_esubst valid_substD(1)\<close>)
  then show ?case by (simp only: eq)
next
  case (Comp \<rho> V As E N \<theta>\<^sub>1 V\<^sub>1 M B r)
  note I = Comp_inv[OF Comp.prems(1) Comp.hyps(1,2)]
  have r1: "infer_res As E (TEnv (Env fmempty \<rho>)) (finsert (Inr \<rho>) V) \<theta>\<^sub>1 V\<^sub>1"
    using Comp.hyps(3) I(1) refl by (rule infer_res_Some)
  from Comp.prems(2) obtain \<theta>\<^sub>2 where r: "r = Some (\<theta>\<^sub>2, V')" and \<theta>: "\<theta> = \<theta>\<^sub>1 \<circ>\<^sub>s \<theta>\<^sub>2"
    by (rule map_option_scompE)
  let ?Bs = "comp_qvars As E \<theta>\<^sub>1 \<rho>"
  have inv2: "infer_inv ?Bs (snd \<theta>\<^sub>1 \<rho>) (tsubst \<theta>\<^sub>1 B) V\<^sub>1" using r1 by (rule I(2))
  have r2: "infer_res ?Bs (snd \<theta>\<^sub>1 \<rho>) (tsubst \<theta>\<^sub>1 B) V\<^sub>1 \<theta>\<^sub>2 V'"
    using Comp.hyps(4) inv2 r by (rule infer_res_Some)
  have v1: "valid_subst \<theta>\<^sub>1" using r1 by (simp add: infer_res_def res_on_def)
  have v2: "valid_subst \<theta>\<^sub>2" using r2 by (simp add: infer_res_def res_on_def)
  have vE: "valid_env E" using Comp.prems(1) by (simp add: infer_inv_def)
  have inv1: "infer_inv As E (TEnv (Env fmempty \<rho>)) (finsert (Inr \<rho>) V)" by (rule I(1))
  have As1: "\<forall>\<alpha> \<in> fset As. Inl \<alpha> \<notin> svar \<theta>\<^sub>1" using r1 inv1 by (rule infer_res_As)
  have Bs2: "\<forall>\<beta> \<in> fset ?Bs. Inl \<beta> \<notin> svar \<theta>\<^sub>2" using r2 inv2 by (rule infer_res_As)
  have As2: "\<forall>\<alpha> \<in> fset As. Inl \<alpha> \<notin> svar \<theta>\<^sub>2"
  proof
    fix \<alpha>
    assume \<alpha>: "\<alpha> \<in> fset As"
    have s2: "svar \<theta>\<^sub>2 \<subseteq> (ftv_env (snd \<theta>\<^sub>1 \<rho>) - Inl ` fset ?Bs) \<union> ftv (tsubst \<theta>\<^sub>1 B) \<union> (fset V' - fset V\<^sub>1)"
      using r2 by (simp add: infer_res_def res_on_def)
    have "ftv_env (snd \<theta>\<^sub>1 \<rho>) \<subseteq> insert (Inr \<rho>) (svar \<theta>\<^sub>1)" by (rule ftv_snd_svar)
    moreover have "ftv (tsubst \<theta>\<^sub>1 B) \<subseteq> ftv B \<union> svar \<theta>\<^sub>1" by (rule ftv_tsubst_svar)
    moreover have "Inl \<alpha> \<notin> ftv B" and "Inl \<alpha> \<in> fset V" using Comp.prems(1) \<alpha> by (auto simp: infer_inv_def)
    moreover have "fset V \<subseteq> fset V\<^sub>1" using r1 by (auto simp: infer_res_def res_on_def)
    ultimately show "Inl \<alpha> \<notin> svar \<theta>\<^sub>2" using s2 As1 \<alpha> by blast
  qed
  have IH1: "sforall_set As (esubst \<theta>\<^sub>1 E) \<triangleright> N : tsubst \<theta>\<^sub>1 (TEnv (Env fmempty \<rho>))"
    using Comp.IH(1)[OF I(1) refl] .
  have IH2: "sforall_set ?Bs (esubst \<theta>\<^sub>2 (snd \<theta>\<^sub>1 \<rho>)) \<triangleright> M : tsubst \<theta>\<^sub>2 (tsubst \<theta>\<^sub>1 B)"
    using Comp.IH(2)[OF inv2 r] .
  have e: "ssubst_env \<theta>\<^sub>2 (sforall_set As (esubst \<theta>\<^sub>1 E)) = sforall_set As (esubst \<theta>\<^sub>2 (esubst \<theta>\<^sub>1 E))"
    using As2 by (rule ssubst_sforall_set)
  from Lemma_8[OF IH1 v2]
  have N: "sforall_set As (esubst \<theta>\<^sub>2 (esubst \<theta>\<^sub>1 E)) \<triangleright> N : TEnv (esubst \<theta>\<^sub>2 (snd \<theta>\<^sub>1 \<rho>))"
    by (simp only: e tsubst_TEnv esubst_var)
  let ?H = "esubst \<theta>\<^sub>2 (snd \<theta>\<^sub>1 \<rho>)"
  let ?F = "Ftv_env (sforall_set As (esubst \<theta>\<^sub>2 (esubst \<theta>\<^sub>1 E)))"
  let ?F1 = "{\<beta>. Inl \<beta> \<in> ftv_env (esubst \<theta>\<^sub>1 E)} - fset As"
  have sub: "fset ?Bs \<subseteq> clos_vars ?H ?F"
  proof
    fix \<beta>
    assume \<beta>: "\<beta> \<in> fset ?Bs"
    then have \<beta>Q: "\<beta> \<in> clos_vars (snd \<theta>\<^sub>1 \<rho>) ?F1" by (simp only: fset_comp_qvars)
    have \<beta>2: "Inl \<beta> \<notin> svar \<theta>\<^sub>2" using Bs2 \<beta> by blast
    have \<beta>F1: "\<beta> \<notin> ?F1" using \<beta>Q by (simp add: clos_vars_def)
    have \<beta>F: "\<beta> \<notin> ?F"
    proof
      assume "\<beta> \<in> ?F"
      then have \<beta>E: "Inl \<beta> \<in> ftv_env (esubst \<theta>\<^sub>2 (esubst \<theta>\<^sub>1 E))" and \<beta>As: "\<beta> \<notin> fset As"
        by (simp_all add: Ftv_sforall_set)
      from \<beta>E obtain w where w: "w \<in> ftv_env (esubst \<theta>\<^sub>1 E)" and \<beta>w: "Inl \<beta> \<in> ftv (vimg \<theta>\<^sub>2 w)"
        using ftv_esubst by blast
      show False
      proof (cases "w \<in> sdom \<theta>\<^sub>2")
        case True
        then have "ftv (vimg \<theta>\<^sub>2 w) \<subseteq> svar \<theta>\<^sub>2" by (rule ftv_vimg_subset_svar)
        with \<beta>w \<beta>2 show False by blast
      next
        case False
        then have "vimg \<theta>\<^sub>2 w = var_ty w" by (simp add: in_sdom_vimg)
        with \<beta>w have "w = Inl \<beta>" by simp
        with w \<beta>As \<beta>F1 show False by simp
      qed
    qed
    have vH: "valid_env (snd \<theta>\<^sub>1 \<rho>)" using v1 by (rule valid_substD(2))
    show "\<beta> \<in> clos_vars ?H ?F" using v2 vH \<beta>Q \<beta>2 \<beta>F by (rule clos_vars_esubst)
  qed
  have "closure ?H ?F = sforall_set (Abs_fset (clos_vars ?H ?F)) ?H" by (rule closure_sforall_set)
  moreover have "sforall_set (Abs_fset (clos_vars ?H ?F)) ?H \<preceq>\<^sub>e sforall_set ?Bs ?H"
    by (rule sforall_set_mono) (use sub in \<open>simp add: Abs_fset_inverse\<close>)
  ultimately have le: "closure ?H ?F \<preceq>\<^sub>e sforall_set ?Bs ?H" by simp
  have "closure ?H ?F \<triangleright> M : tsubst \<theta>\<^sub>2 (tsubst \<theta>\<^sub>1 B)" using IH2 le by (rule Lemma_3)
  with N have "sforall_set As (esubst \<theta>\<^sub>2 (esubst \<theta>\<^sub>1 E)) \<triangleright> Comp M N : tsubst \<theta>\<^sub>2 (tsubst \<theta>\<^sub>1 B)"
    by (rule sdtyping.Comp)
  then show ?case unfolding \<theta> by (simp only: esubst_scomp tsubst_scomp)
next
  case (Extn \<alpha> V \<gamma> \<rho> x As E M \<theta>\<^sub>1 V\<^sub>1 N \<theta>\<^sub>2 V\<^sub>2 A r)
  note I = Extn_inv[OF Extn.prems(1) Extn.hyps(1-5)]
  let ?V0 = "finsert (Inl \<alpha>) (finsert (Inl \<gamma>) (finsert (Inr \<rho>) V))"
  let ?G = "TEnv (\<lbrace>x : TVar \<gamma>\<rbrace> Env fmempty \<rho>)"
  have r1: "infer_res As E (TVar \<alpha>) ?V0 \<theta>\<^sub>1 V\<^sub>1" using Extn.hyps(6) I(1) refl by (rule infer_res_Some)
  have r2: "infer_res As (esubst \<theta>\<^sub>1 E) ?G V\<^sub>1 \<theta>\<^sub>2 V\<^sub>2"
    using Extn.hyps(7) I(2)[OF r1] refl by (rule infer_res_Some)
  from Extn.prems(2) obtain \<theta>\<^sub>3 where r: "r = Some (\<theta>\<^sub>3, V')" and \<theta>: "\<theta> = \<theta>\<^sub>1 \<circ>\<^sub>s \<theta>\<^sub>2 \<circ>\<^sub>s \<theta>\<^sub>3"
    by (rule map_option_scompE)
  have u: "unify (tsubst \<theta>\<^sub>2 (tsubst \<theta>\<^sub>1 A)) (TEnv (\<lbrace>x : tsubst \<theta>\<^sub>2 (fst \<theta>\<^sub>1 \<alpha>)\<rbrace> snd \<theta>\<^sub>2 \<rho>)) V\<^sub>2
      (Some (\<theta>\<^sub>3, V'))"
    using Extn.hyps(8) r by simp
  have vf: "valid_ty (tsubst \<theta>\<^sub>2 (tsubst \<theta>\<^sub>1 A))" "valid_ty (TEnv (\<lbrace>x : tsubst \<theta>\<^sub>2 (fst \<theta>\<^sub>1 \<alpha>)\<rbrace> snd \<theta>\<^sub>2 \<rho>))"
    "ftv (tsubst \<theta>\<^sub>2 (tsubst \<theta>\<^sub>1 A)) \<union> ftv (TEnv (\<lbrace>x : tsubst \<theta>\<^sub>2 (fst \<theta>\<^sub>1 \<alpha>)\<rbrace> snd \<theta>\<^sub>2 \<rho>)) \<subseteq> fset V\<^sub>2"
    using I(3)[OF r1 r2] by blast+
  have ru: "res_on (ftv (tsubst \<theta>\<^sub>2 (tsubst \<theta>\<^sub>1 A)) \<union> ftv (TEnv (\<lbrace>x : tsubst \<theta>\<^sub>2 (fst \<theta>\<^sub>1 \<alpha>)\<rbrace> snd \<theta>\<^sub>2 \<rho>)))
      V\<^sub>2 \<theta>\<^sub>3 V'"
    using vf u by (rule unify_res_on)
  have As1: "\<forall>\<delta> \<in> fset As. Inl \<delta> \<notin> svar \<theta>\<^sub>1" using r1 I(1) by (rule infer_res_As)
  have As2: "\<forall>\<delta> \<in> fset As. Inl \<delta> \<notin> svar \<theta>\<^sub>2" using r2 I(2)[OF r1] by (rule infer_res_As)
  have v1: "valid_subst \<theta>\<^sub>1" using r1 by (simp add: infer_res_def res_on_def)
  have v2: "valid_subst \<theta>\<^sub>2" using r2 by (simp add: infer_res_def res_on_def)
  have v3: "valid_subst \<theta>\<^sub>3" using ru by (simp add: res_on_def)
  have As3: "\<forall>\<delta> \<in> fset As. Inl \<delta> \<notin> svar \<theta>\<^sub>3"
  proof (rule res_on_As[OF ru])
    have AsV: "Inl ` fset As \<subseteq> fset V" and AsA: "\<forall>\<delta> \<in> fset As. Inl \<delta> \<notin> ftv A"
      using Extn.prems(1) by (simp_all add: infer_inv_def)
    have "fset V \<subseteq> fset V\<^sub>1" and "fset V\<^sub>1 \<subseteq> fset V\<^sub>2" using r1 r2 by (auto simp: infer_res_def res_on_def)
    with AsV show "Inl ` fset As \<subseteq> fset V\<^sub>2" by blast
    have \<alpha>As: "\<alpha> \<notin> fset As" using Extn.hyps(1) AsV by auto
    have x2: "x |\<notin>| edom (snd \<theta>\<^sub>2 \<rho>)" using valid_substD(3)[OF v2, of \<rho>] Extn.hyps(5) by auto
    have "ftv (tsubst \<theta>\<^sub>2 (tsubst \<theta>\<^sub>1 A)) \<subseteq> ftv (tsubst \<theta>\<^sub>1 A) \<union> svar \<theta>\<^sub>2" by (rule ftv_tsubst_svar)
    moreover have "ftv (tsubst \<theta>\<^sub>1 A) \<subseteq> ftv A \<union> svar \<theta>\<^sub>1" by (rule ftv_tsubst_svar)
    moreover have "ftv (TEnv (\<lbrace>x : tsubst \<theta>\<^sub>2 (fst \<theta>\<^sub>1 \<alpha>)\<rbrace> snd \<theta>\<^sub>2 \<rho>)) =
        ftv (tsubst \<theta>\<^sub>2 (fst \<theta>\<^sub>1 \<alpha>)) \<union> ftv_env (snd \<theta>\<^sub>2 \<rho>)"
      using x2 by (simp add: ftv_env_ext)
    moreover have "ftv (tsubst \<theta>\<^sub>2 (fst \<theta>\<^sub>1 \<alpha>)) \<subseteq> ftv (fst \<theta>\<^sub>1 \<alpha>) \<union> svar \<theta>\<^sub>2" by (rule ftv_tsubst_svar)
    moreover have "ftv (fst \<theta>\<^sub>1 \<alpha>) \<subseteq> insert (Inl \<alpha>) (svar \<theta>\<^sub>1)" by (rule ftv_fst_svar)
    moreover have "ftv_env (snd \<theta>\<^sub>2 \<rho>) \<subseteq> insert (Inr \<rho>) (svar \<theta>\<^sub>2)" by (rule ftv_snd_svar)
    ultimately have sub3: "ftv (tsubst \<theta>\<^sub>2 (tsubst \<theta>\<^sub>1 A)) \<union>
        ftv (TEnv (\<lbrace>x : tsubst \<theta>\<^sub>2 (fst \<theta>\<^sub>1 \<alpha>)\<rbrace> snd \<theta>\<^sub>2 \<rho>)) \<subseteq>
        ftv A \<union> svar \<theta>\<^sub>1 \<union> svar \<theta>\<^sub>2 \<union> {Inl \<alpha>, Inr \<rho>}"
      by blast
    show "\<forall>\<delta> \<in> fset As. Inl \<delta> \<notin> ftv (tsubst \<theta>\<^sub>2 (tsubst \<theta>\<^sub>1 A)) \<union>
        ftv (TEnv (\<lbrace>x : tsubst \<theta>\<^sub>2 (fst \<theta>\<^sub>1 \<alpha>)\<rbrace> snd \<theta>\<^sub>2 \<rho>))"
    proof (intro ballI notI)
      fix \<delta>
      assume \<delta>: "\<delta> \<in> fset As"
        and \<delta>in: "Inl \<delta> \<in> ftv (tsubst \<theta>\<^sub>2 (tsubst \<theta>\<^sub>1 A)) \<union>
          ftv (TEnv (\<lbrace>x : tsubst \<theta>\<^sub>2 (fst \<theta>\<^sub>1 \<alpha>)\<rbrace> snd \<theta>\<^sub>2 \<rho>))"
      from sub3 \<delta>in have "Inl \<delta> \<in> ftv A \<union> svar \<theta>\<^sub>1 \<union> svar \<theta>\<^sub>2 \<union> {Inl \<alpha>, Inr \<rho>}" by (rule subsetD)
      with \<delta> As1 As2 AsA \<alpha>As show False by auto
    qed
  qed
  have IH1: "sforall_set As (esubst \<theta>\<^sub>1 E) \<triangleright> M : tsubst \<theta>\<^sub>1 (TVar \<alpha>)"
    using Extn.IH(1)[OF I(1) refl] .
  have IH2: "sforall_set As (esubst \<theta>\<^sub>2 (esubst \<theta>\<^sub>1 E)) \<triangleright> N : tsubst \<theta>\<^sub>2 ?G"
    using Extn.IH(2)[OF I(2)[OF r1] refl] .
  let ?\<theta>12 = "\<theta>\<^sub>1 \<circ>\<^sub>s \<theta>\<^sub>2"
  have As12: "\<forall>\<delta> \<in> fset As. Inl \<delta> \<notin> svar ?\<theta>12" using As1 As2 by (rule svar_scomp_As)
  have e2: "ssubst_env \<theta>\<^sub>2 (sforall_set As (esubst \<theta>\<^sub>1 E)) = sforall_set As (esubst \<theta>\<^sub>2 (esubst \<theta>\<^sub>1 E))"
    using As2 by (rule ssubst_sforall_set)
  have e3: "ssubst_env \<theta>\<^sub>3 (sforall_set As (esubst \<theta>\<^sub>2 (esubst \<theta>\<^sub>1 E))) =
      sforall_set As (esubst \<theta>\<^sub>3 (esubst \<theta>\<^sub>2 (esubst \<theta>\<^sub>1 E)))"
    using As3 by (rule ssubst_sforall_set)
  from Lemma_8[OF Lemma_8[OF IH1 v2] v3]
  have M: "sforall_set As (esubst \<theta>\<^sub>3 (esubst \<theta>\<^sub>2 (esubst \<theta>\<^sub>1 E))) \<triangleright> M :
      tsubst \<theta>\<^sub>3 (tsubst \<theta>\<^sub>2 (tsubst \<theta>\<^sub>1 (TVar \<alpha>)))"
    by (simp only: e2 e3)
  have x\<rho>: "x |\<in>| pvar (erow (Env fmempty \<rho>))" using Extn.hyps(5) by simp
  have g2: "tsubst \<theta>\<^sub>2 ?G = TEnv (\<lbrace>x : tsubst \<theta>\<^sub>2 (TVar \<gamma>)\<rbrace> snd \<theta>\<^sub>2 \<rho>)"
    by (simp only: tsubst_TEnv esubst_ext[OF v2 x\<rho>] esubst_var)
  have xp2: "x |\<in>| pvar (erow (snd \<theta>\<^sub>2 \<rho>))" using valid_substD(4)[OF v2, of \<rho>] Extn.hyps(5) by auto
  have g3: "esubst \<theta>\<^sub>3 (\<lbrace>x : tsubst \<theta>\<^sub>2 (TVar \<gamma>)\<rbrace> snd \<theta>\<^sub>2 \<rho>) =
      \<lbrace>x : tsubst \<theta>\<^sub>3 (tsubst \<theta>\<^sub>2 (TVar \<gamma>))\<rbrace> esubst \<theta>\<^sub>3 (snd \<theta>\<^sub>2 \<rho>)"
    using v3 xp2 by (rule esubst_ext)
  from Lemma_8[OF IH2 v3]
  have N0: "sforall_set As (esubst \<theta>\<^sub>3 (esubst \<theta>\<^sub>2 (esubst \<theta>\<^sub>1 E))) \<triangleright> N :
      tsubst \<theta>\<^sub>3 (TEnv (\<lbrace>x : tsubst \<theta>\<^sub>2 (TVar \<gamma>)\<rbrace> snd \<theta>\<^sub>2 \<rho>))"
    by (simp only: e3 g2)
  then have N: "sforall_set As (esubst \<theta>\<^sub>3 (esubst \<theta>\<^sub>2 (esubst \<theta>\<^sub>1 E))) \<triangleright> N :
      TEnv (\<lbrace>x : tsubst \<theta>\<^sub>3 (tsubst \<theta>\<^sub>2 (TVar \<gamma>))\<rbrace> esubst \<theta>\<^sub>3 (snd \<theta>\<^sub>2 \<rho>))"
    by (simp only: tsubst_TEnv g3)
  have x3: "x |\<notin>| edom (esubst \<theta>\<^sub>3 (snd \<theta>\<^sub>2 \<rho>))"
  proof -
    have "x |\<notin>| edom (snd \<theta>\<^sub>2 \<rho>)" using valid_substD(3)[OF v2, of \<rho>] Extn.hyps(5) by auto
    moreover have "x |\<notin>| edom (snd \<theta>\<^sub>3 (erow (snd \<theta>\<^sub>2 \<rho>)))"
      using valid_substD(3)[OF v3, of "erow (snd \<theta>\<^sub>2 \<rho>)"] xp2 by auto
    ultimately show ?thesis by (simp add: edom_esubst)
  qed
  from M N x3
  have X: "sforall_set As (esubst \<theta>\<^sub>3 (esubst \<theta>\<^sub>2 (esubst \<theta>\<^sub>1 E))) \<triangleright> Extn M x N :
      TEnv (\<lbrace>x : tsubst \<theta>\<^sub>3 (tsubst \<theta>\<^sub>2 (tsubst \<theta>\<^sub>1 (TVar \<alpha>)))\<rbrace> esubst \<theta>\<^sub>3 (snd \<theta>\<^sub>2 \<rho>))"
    by (rule sdtyping.Extn)
  have "tsubst \<theta>\<^sub>3 (tsubst \<theta>\<^sub>2 (tsubst \<theta>\<^sub>1 A)) = tsubst \<theta>\<^sub>3 (TEnv (\<lbrace>x : tsubst \<theta>\<^sub>2 (fst \<theta>\<^sub>1 \<alpha>)\<rbrace> snd \<theta>\<^sub>2 \<rho>))"
    using Theorem_4(1)[OF u] .
  also have "\<dots> = TEnv (\<lbrace>x : tsubst \<theta>\<^sub>3 (tsubst \<theta>\<^sub>2 (tsubst \<theta>\<^sub>1 (TVar \<alpha>)))\<rbrace> esubst \<theta>\<^sub>3 (snd \<theta>\<^sub>2 \<rho>))"
    by (simp only: tsubst_TEnv tsubst_TVar' esubst_ext[OF v3 xp2])
  finally have eqA: "tsubst \<theta>\<^sub>3 (tsubst \<theta>\<^sub>2 (tsubst \<theta>\<^sub>1 A)) =
      TEnv (\<lbrace>x : tsubst \<theta>\<^sub>3 (tsubst \<theta>\<^sub>2 (tsubst \<theta>\<^sub>1 (TVar \<alpha>)))\<rbrace> esubst \<theta>\<^sub>3 (snd \<theta>\<^sub>2 \<rho>))" .
  show ?case unfolding \<theta> using X by (simp only: eqA esubst_scomp tsubst_scomp)
qed simp_all

theorem Theorem_7:
  assumes "infer As E M A V (Some (\<theta>, V'))" and "infer_inv As E A V"
  shows "ssubst_env \<theta> (sforall_set As E) \<triangleright> M : tsubst \<theta> A"
  using infer_sound[OF assms refl] by (simp only: Lemma_9(5)[OF assms])

subsection \<open>Theorem 8: soundness for \<open>\<turnstile>\<close>\<close>

text \<open>Theorem 8 (note G38) follows from Theorem 7 and Lemma 4, with the closure of
  Definition 19 as revised (note G21).\<close>

theorem Theorem_8:
  assumes "infer As E M A V (Some (\<theta>, V'))" and "infer_inv As E A V"
  shows "dist (ssubst_env \<theta> (sforall_set As E)) \<turnstile> M : ug (smono (tsubst \<theta> A))"
  using Theorem_7[OF assms] by (rule Lemma_4)

subsection \<open>Inversion of infer\<close>

lemma infer_Var_SomeE:
  assumes "infer As E (Var x) A V (Some (\<theta>, V'))"
  obtains h \<rho> where "inj_on h (fset As)" "\<forall>\<alpha> \<in> fset As. Inl (h \<alpha>) |\<notin>| V" "Inr \<rho> |\<notin>| V"
    "pvar \<rho> = {|x|}"
    "unify (TEnv (esubst (qsubst (fset As) (\<lambda>\<alpha>. TVar (h \<alpha>))) E)) (TEnv (\<lbrace>x : A\<rbrace> Env fmempty \<rho>))
      (finsert (Inr \<rho>) (V |\<union>| (\<lambda>\<alpha>. Inl (h \<alpha>)) |`| As)) (Some (\<theta>, V'))"
proof -
  from assms have "\<exists>h \<rho>. inj_on h (fset As) \<and> (\<forall>\<alpha> \<in> fset As. Inl (h \<alpha>) |\<notin>| V) \<and> Inr \<rho> |\<notin>| V \<and>
      pvar \<rho> = {|x|} \<and>
      unify (TEnv (esubst (qsubst (fset As) (\<lambda>\<alpha>. TVar (h \<alpha>))) E)) (TEnv (\<lbrace>x : A\<rbrace> Env fmempty \<rho>))
        (finsert (Inr \<rho>) (V |\<union>| (\<lambda>\<alpha>. Inl (h \<alpha>)) |`| As)) (Some (\<theta>, V'))"
    by (cases rule: infer.cases) (auto simp del: split_paired_Ex split_paired_All)
  then show ?thesis using that by blast
qed

lemma infer_Comp_SomeE:
  assumes "infer As E (Comp M N) B V (Some (\<theta>, V'))"
  obtains \<rho> \<theta>\<^sub>1 V\<^sub>1 \<theta>\<^sub>2 where "Inr \<rho> |\<notin>| V" "pvar \<rho> = {||}"
    "infer As E N (TEnv (Env fmempty \<rho>)) (finsert (Inr \<rho>) V) (Some (\<theta>\<^sub>1, V\<^sub>1))"
    "infer (comp_qvars As E \<theta>\<^sub>1 \<rho>) (snd \<theta>\<^sub>1 \<rho>) M (tsubst \<theta>\<^sub>1 B) V\<^sub>1 (Some (\<theta>\<^sub>2, V'))"
    "\<theta> = \<theta>\<^sub>1 \<circ>\<^sub>s \<theta>\<^sub>2"
proof -
  from assms have "\<exists>\<rho> \<theta>\<^sub>1 V\<^sub>1 r. Inr \<rho> |\<notin>| V \<and> pvar \<rho> = {||} \<and>
      infer As E N (TEnv (Env fmempty \<rho>)) (finsert (Inr \<rho>) V) (Some (\<theta>\<^sub>1, V\<^sub>1)) \<and>
      infer (comp_qvars As E \<theta>\<^sub>1 \<rho>) (snd \<theta>\<^sub>1 \<rho>) M (tsubst \<theta>\<^sub>1 B) V\<^sub>1 r \<and>
      map_option (\<lambda>(\<theta>\<^sub>2, V\<^sub>2). (\<theta>\<^sub>1 \<circ>\<^sub>s \<theta>\<^sub>2, V\<^sub>2)) r = Some (\<theta>, V')"
    by (cases rule: infer.cases) (auto simp del: split_paired_Ex split_paired_All)
  then obtain \<rho> \<theta>\<^sub>1 V\<^sub>1 r where h: "Inr \<rho> |\<notin>| V" "pvar \<rho> = {||}"
    "infer As E N (TEnv (Env fmempty \<rho>)) (finsert (Inr \<rho>) V) (Some (\<theta>\<^sub>1, V\<^sub>1))"
    "infer (comp_qvars As E \<theta>\<^sub>1 \<rho>) (snd \<theta>\<^sub>1 \<rho>) M (tsubst \<theta>\<^sub>1 B) V\<^sub>1 r"
    and m: "map_option (\<lambda>(\<theta>\<^sub>2, V\<^sub>2). (\<theta>\<^sub>1 \<circ>\<^sub>s \<theta>\<^sub>2, V\<^sub>2)) r = Some (\<theta>, V')"
    by blast
  from m obtain \<theta>\<^sub>2 where r: "r = Some (\<theta>\<^sub>2, V')" and \<theta>: "\<theta> = \<theta>\<^sub>1 \<circ>\<^sub>s \<theta>\<^sub>2" by (rule map_option_scompE)
  show ?thesis using h(1-3) h(4)[unfolded r] \<theta> by (rule that)
qed

subsection \<open>Theorems 9 and 10 are false in general (notes G39 and G40)\<close>

text \<open>Facts for the counterexample: in a closure, a binding can be used with any instance of
  the quantified type variables, and in an environment monotype the self-application
  \<open>f f\<close> has no type.\<close>

lemma closure_Var_inst:
  assumes H: "valid_env H" and y: "elookup H y = Some A" and f: "\<forall>i. valid_ty (f i)"
  shows "closure H F \<triangleright> Var y : tsubst (qsubst (clos_vars H F) f) A"
proof -
  obtain m \<rho> where c: "closure H F = SE m \<rho>" by (cases "closure H F")
  have lk: "fmlookup m y = Some (sclose_map (clos_map H F) (smono A))"
    using fmlookup_closure[OF c, of y] y by simp
  have "valid_senv (closure H F)" using H by simp
  then have v: "valid_senv (SE m \<rho>)" by (simp only: c)
  have eq: "sinst f (sclose_map (clos_map H F) (smono A)) = tsubst (qsubst (clos_vars H F) f) A"
    by (rule sinst_closure_bind)
  have "SE m \<rho> \<triangleright> Var y : sinst f (sclose_map (clos_map H F) (smono A))"
    by (rule sdtyping.Var[OF lk v f])
  then have "SE m \<rho> \<triangleright> Var y : tsubst (qsubst (clos_vars H F) f) A" by (simp only: eq)
  then show ?thesis by (simp only: c)
qed

lemma mono_self_app_untypable: "\<not> smono_env H \<triangleright> App (Var f) (Var f) : T"
proof
  assume "smono_env H \<triangleright> App (Var f) (Var f) : T"
  then obtain B where F1: "smono_env H \<triangleright> Var f : B \<rightarrow> T" and F2: "smono_env H \<triangleright> Var f : B"
    by (auto elim: sdtyping_AppE)
  have lk: "C = the (elookup H f)" if C: "smono_env H \<triangleright> Var f : C" for C
  proof -
    obtain n \<rho>' where H: "H = Env n \<rho>'" by (cases H)
    from C H have "SE (fmmap smono n) \<rho>' \<triangleright> Var f : C" by simp
    then obtain \<sigma>' g where C\<sigma>: "C = sinst g \<sigma>'" and lk: "fmlookup (fmmap smono n) f = Some \<sigma>'"
      by (auto elim: sdtyping_SE_VarE)
    from lk obtain Tf where Tf: "fmlookup n f = Some Tf" and \<sigma>': "\<sigma>' = smono Tf"
      by (cases "fmlookup n f") auto
    from C\<sigma> \<sigma>' have "C = Tf" by simp
    with H Tf show ?thesis by simp
  qed
  from lk[OF F1] lk[OF F2] have "B \<rightarrow> T = B" by simp
  with fun_neq_self show False by blast
qed

lemma sforall_set_empty [simp]: "sforall_set {||} F = smono_env F"
  unfolding sforall_set_def by (rule sclose_map_env_idle) simp

text \<open>The counterexample of note G39: \<open>E = {x : \<alpha>}\<rho>\<^sub>0\<close> with \<open>x \<in> PVar(\<rho>\<^sub>0)\<close>, \<open>{\<alpha>\<^sub>1, \<dots>, \<alpha>\<^sub>n} = {\<alpha>}\<close>,
  \<open>M = (w w) \<circ> x\<close> and \<open>A = \<delta> \<rightarrow> \<delta>\<close>.  With \<open>H = {w : \<gamma> \<rightarrow> \<gamma>}\<rho>\<^sub>t\<close> for the instance of \<open>\<alpha>\<close>, the closure
  \<open>\<forall>(H, \<forall>\<alpha>.E) = \<forall>\<gamma>.H\<close> types \<open>w w\<close>, so \<open>\<forall>\<alpha>.E \<triangleright> M : A\<close>.\<close>

lemma G39_typing:
  assumes px: "x |\<in>| pvar \<rho>\<^sub>0"
  shows "sforall_set {|\<alpha>|} (\<lbrace>x : TVar \<alpha>\<rbrace> Env fmempty \<rho>\<^sub>0) \<triangleright> Comp (App (Var w) (Var w)) (Var x) :
    TVar \<delta> \<rightarrow> TVar \<delta>"
proof -
  let ?\<rho>t = "EVar {|w|} 0"
  let ?\<gamma> = "0 :: tvar"
  let ?H = "\<lbrace>w : TVar ?\<gamma> \<rightarrow> TVar ?\<gamma>\<rbrace> Env fmempty ?\<rho>t"
  let ?\<epsilon> = "sforall_set {|\<alpha>|} (\<lbrace>x : TVar \<alpha>\<rbrace> Env fmempty \<rho>\<^sub>0)"
  have \<epsilon>: "?\<epsilon> = SE (fmupd x (SBnd \<alpha>) fmempty) \<rho>\<^sub>0" by (simp add: sforall_set_def fmmap_fmupd)
  have vH: "valid_env ?H" by (simp add: valid_single_env)
  have v\<epsilon>: "valid_senv (SE (fmupd x (SBnd \<alpha>) fmempty) \<rho>\<^sub>0)" using px by simp
  have "SE (fmupd x (SBnd \<alpha>) fmempty) \<rho>\<^sub>0 \<triangleright> Var x : sinst (\<lambda>_. TEnv ?H) (SBnd \<alpha>)"
    by (rule sdtyping.Var) (use v\<epsilon> vH in simp_all)
  then have N: "?\<epsilon> \<triangleright> Var x : TEnv ?H" by (simp only: \<epsilon> sinst.simps)
  have F: "Ftv_env ?\<epsilon> = {}" by (auto simp: Ftv_sforall_set ftv_single_env)
  have \<gamma>Q: "?\<gamma> \<in> clos_vars ?H {}"
    unfolding clos_vars_def
  proof (intro CollectI conjI ex1I)
    show "?\<gamma> \<notin> {}" by simp
    show "\<exists>A. elookup ?H w = Some A \<and> Inl ?\<gamma> \<in> ftv A" by simp
    show "y = w" if "\<exists>A. elookup ?H y = Some A \<and> Inl ?\<gamma> \<in> ftv A" for y
      using that by (auto split: if_splits)
  qed
  have lw: "elookup ?H w = Some (TVar ?\<gamma> \<rightarrow> TVar ?\<gamma>)" by simp
  have i1: "tsubst (qsubst (clos_vars ?H {}) (\<lambda>_. TVar \<delta> \<rightarrow> TVar \<delta>)) (TVar ?\<gamma> \<rightarrow> TVar ?\<gamma>) =
      (TVar \<delta> \<rightarrow> TVar \<delta>) \<rightarrow> (TVar \<delta> \<rightarrow> TVar \<delta>)"
    using \<gamma>Q by (simp add: qsubst_def)
  have i2: "tsubst (qsubst (clos_vars ?H {}) (\<lambda>_. TVar \<delta>)) (TVar ?\<gamma> \<rightarrow> TVar ?\<gamma>) = TVar \<delta> \<rightarrow> TVar \<delta>"
    using \<gamma>Q by (simp add: qsubst_def)
  have "closure ?H {} \<triangleright> Var w : tsubst (qsubst (clos_vars ?H {}) (\<lambda>_. TVar \<delta> \<rightarrow> TVar \<delta>))
      (TVar ?\<gamma> \<rightarrow> TVar ?\<gamma>)"
    by (rule closure_Var_inst[OF vH lw]) simp
  then have W1: "closure ?H {} \<triangleright> Var w : (TVar \<delta> \<rightarrow> TVar \<delta>) \<rightarrow> (TVar \<delta> \<rightarrow> TVar \<delta>)"
    by (simp only: i1)
  have "closure ?H {} \<triangleright> Var w : tsubst (qsubst (clos_vars ?H {}) (\<lambda>_. TVar \<delta>)) (TVar ?\<gamma> \<rightarrow> TVar ?\<gamma>)"
    by (rule closure_Var_inst[OF vH lw]) simp
  then have W2: "closure ?H {} \<triangleright> Var w : TVar \<delta> \<rightarrow> TVar \<delta>" by (simp only: i2)
  have "closure ?H {} \<triangleright> App (Var w) (Var w) : TVar \<delta> \<rightarrow> TVar \<delta>" using W1 W2 by (rule sdtyping.App)
  then have "closure ?H (Ftv_env ?\<epsilon>) \<triangleright> App (Var w) (Var w) : TVar \<delta> \<rightarrow> TVar \<delta>" by (simp only: F)
  with N show ?thesis by (rule sdtyping.Comp)
qed

text \<open>No run of infer succeeds on these inputs.  The first call gives \<open>x\<close> the type \<open>\<rho>\<^sub>1\<close>, the
  fresh environment type variable of the case \<open>M \<circ> N\<close>: \<open>\<rho>\<^sub>1\<theta>\<^sub>1\<close> has no bindings, since \<open>\<theta>\<^sub>1\<close> is a
  most general unifier and \<open>[\<alpha>' := \<rho>\<^sub>1, \<rho>' := \<rho>\<^sub>0]\<close> is a unifier.  So no type variable is
  quantified, and by Theorem 7 the second call would type \<open>w w\<close> in an environment monotype.\<close>

lemma G39_infer_fails:
  assumes px: "x |\<in>| pvar \<rho>\<^sub>0" and inv: "infer_inv {|\<alpha>|} (\<lbrace>x : TVar \<alpha>\<rbrace> Env fmempty \<rho>\<^sub>0) A V"
    and r: "infer {|\<alpha>|} (\<lbrace>x : TVar \<alpha>\<rbrace> Env fmempty \<rho>\<^sub>0) (Comp (App (Var w) (Var w)) (Var x)) A V r"
  shows "r = None"
proof (rule ccontr)
  let ?E = "\<lbrace>x : TVar \<alpha>\<rbrace> Env fmempty \<rho>\<^sub>0"
  assume "r \<noteq> None"
  then obtain \<theta> V' where "r = Some (\<theta>, V')" by auto
  with r have r': "infer {|\<alpha>|} ?E (Comp (App (Var w) (Var w)) (Var x)) A V (Some (\<theta>, V'))" by simp
  then obtain \<rho>\<^sub>1 \<theta>\<^sub>1 V\<^sub>1 \<theta>\<^sub>2 where \<rho>\<^sub>1: "Inr \<rho>\<^sub>1 |\<notin>| V" "pvar \<rho>\<^sub>1 = {||}"
    and r1: "infer {|\<alpha>|} ?E (Var x) (TEnv (Env fmempty \<rho>\<^sub>1)) (finsert (Inr \<rho>\<^sub>1) V) (Some (\<theta>\<^sub>1, V\<^sub>1))"
    and r2: "infer (comp_qvars {|\<alpha>|} ?E \<theta>\<^sub>1 \<rho>\<^sub>1) (snd \<theta>\<^sub>1 \<rho>\<^sub>1) (App (Var w) (Var w)) (tsubst \<theta>\<^sub>1 A) V\<^sub>1
      (Some (\<theta>\<^sub>2, V'))"
    and "\<theta> = \<theta>\<^sub>1 \<circ>\<^sub>s \<theta>\<^sub>2"
    by (rule infer_Comp_SomeE)
  note CI = Comp_inv[OF inv \<rho>\<^sub>1]
  let ?V1 = "finsert (Inr \<rho>\<^sub>1) V"
  from r1 obtain h \<rho>' where "inj_on h (fset {|\<alpha>|})"
    and h: "\<forall>\<beta> \<in> fset {|\<alpha>|}. Inl (h \<beta>) |\<notin>| ?V1" and \<rho>': "Inr \<rho>' |\<notin>| ?V1" "pvar \<rho>' = {|x|}"
    and u: "unify (TEnv (esubst (qsubst (fset {|\<alpha>|}) (\<lambda>\<beta>. TVar (h \<beta>))) ?E))
      (TEnv (\<lbrace>x : TEnv (Env fmempty \<rho>\<^sub>1)\<rbrace> Env fmempty \<rho>'))
      (finsert (Inr \<rho>') (?V1 |\<union>| (\<lambda>\<beta>. Inl (h \<beta>)) |`| {|\<alpha>|})) (Some (\<theta>\<^sub>1, V\<^sub>1))"
    by (rule infer_Var_SomeE)
  note UI = Var_unify_inv[OF CI(1) h \<rho>']
  let ?A1 = "TEnv (esubst (qsubst (fset {|\<alpha>|}) (\<lambda>\<beta>. TVar (h \<beta>))) ?E)"
  let ?B1 = "TEnv (\<lbrace>x : TEnv (Env fmempty \<rho>\<^sub>1)\<rbrace> Env fmempty \<rho>')"
  have A1: "?A1 = TEnv (\<lbrace>x : TVar (h \<alpha>)\<rbrace> Env fmempty \<rho>\<^sub>0)" by (simp add: qsubst_def fmmap_fmupd)
  have mgu: "ty_mgu \<theta>\<^sub>1 ?A1 ?B1" using UI(1-3) u by (rule unify_mgu)
  have \<rho>0V: "Inr \<rho>\<^sub>0 |\<in>| V" using inv by (auto simp: infer_inv_def)
  have \<rho>'0: "\<rho>' \<noteq> \<rho>\<^sub>0" "\<rho>\<^sub>0 \<noteq> \<rho>'" and \<rho>'1: "\<rho>' \<noteq> \<rho>\<^sub>1" "\<rho>\<^sub>1 \<noteq> \<rho>'"
    using \<rho>'(1) \<rho>0V by auto
  define \<tau>\<^sub>0 where "\<tau>\<^sub>0 = (TVar(h \<alpha> := TEnv (Env fmempty \<rho>\<^sub>1)), (\<lambda>\<sigma>. Env fmempty \<sigma>)(\<rho>' := Env fmempty \<rho>\<^sub>0))"
  have v\<tau>0: "valid_subst \<tau>\<^sub>0"
  proof -
    have "sdom \<tau>\<^sub>0 \<subseteq> {Inl (h \<alpha>), Inr \<rho>'}" by (auto simp: sdom_def \<tau>\<^sub>0_def split: if_splits)
    then have "finite (sdom \<tau>\<^sub>0)" by (rule finite_subset) simp
    then show ?thesis using px \<rho>'(2) by (auto simp: valid_subst_def \<tau>\<^sub>0_def)
  qed
  have "tsubst \<tau>\<^sub>0 ?A1 = tsubst \<tau>\<^sub>0 ?B1"
    unfolding A1 using \<rho>'0 \<rho>'1 by (simp add: \<tau>\<^sub>0_def fmmap_fmupd)
  with v\<tau>0 have "ty_unifier \<tau>\<^sub>0 ?A1 ?B1" by (simp add: ty_unifier_def)
  with mgu have "ty_more_general \<theta>\<^sub>1 \<tau>\<^sub>0 ?A1 ?B1" unfolding ty_mgu_def by blast
  then obtain \<mu> where "\<forall>v \<in> ftv ?A1 \<union> ftv ?B1. vimg \<tau>\<^sub>0 v = tsubst \<mu> (vimg \<theta>\<^sub>1 v)"
    by (auto simp: ty_more_general_def more_general_on_iff)
  moreover have "Inr \<rho>\<^sub>1 \<in> ftv ?B1" by (simp add: ftv_single_env)
  ultimately have "vimg \<tau>\<^sub>0 (Inr \<rho>\<^sub>1) = tsubst \<mu> (vimg \<theta>\<^sub>1 (Inr \<rho>\<^sub>1))" by blast
  then have e0: "Env fmempty \<rho>\<^sub>1 = esubst \<mu> (snd \<theta>\<^sub>1 \<rho>\<^sub>1)" using \<rho>'1 by (simp add: \<tau>\<^sub>0_def)
  have "edom (esubst \<mu> (snd \<theta>\<^sub>1 \<rho>\<^sub>1)) = edom (Env fmempty \<rho>\<^sub>1)" using e0 by simp
  then have ed: "edom (snd \<theta>\<^sub>1 \<rho>\<^sub>1) = {||}" by (auto simp: edom_esubst)
  define \<rho>'' where "\<rho>'' = erow (snd \<theta>\<^sub>1 \<rho>\<^sub>1)"
  have s1: "snd \<theta>\<^sub>1 \<rho>\<^sub>1 = Env fmempty \<rho>''"
  proof (rule env_eqI)
    show "erow (snd \<theta>\<^sub>1 \<rho>\<^sub>1) = erow (Env fmempty \<rho>'')" by (simp add: \<rho>''_def)
    show "elookup (snd \<theta>\<^sub>1 \<rho>\<^sub>1) y = elookup (Env fmempty \<rho>'') y" for y
      using ed by (simp add: elookup_None_iff)
  qed
  have cq: "clos_vars (Env fmempty \<rho>'') F = {}" for F by (auto dest: clos_vars_Ftv)
  have "fset (comp_qvars {|\<alpha>|} ?E \<theta>\<^sub>1 \<rho>\<^sub>1) =
      clos_vars (snd \<theta>\<^sub>1 \<rho>\<^sub>1) ({\<beta>. Inl \<beta> \<in> ftv_env (esubst \<theta>\<^sub>1 ?E)} - fset {|\<alpha>|})"
    by (rule fset_comp_qvars)
  also have "\<dots> = {}" by (simp only: s1 cq)
  finally have "fset (comp_qvars {|\<alpha>|} ?E \<theta>\<^sub>1 \<rho>\<^sub>1) = {}" .
  then have Bs: "comp_qvars {|\<alpha>|} ?E \<theta>\<^sub>1 \<rho>\<^sub>1 = {||}" by (metis bot_fset.rep_eq fset_inverse)
  have res1: "infer_res {|\<alpha>|} ?E (TEnv (Env fmempty \<rho>\<^sub>1)) ?V1 \<theta>\<^sub>1 V\<^sub>1"
    using r1 CI(1) refl by (rule infer_res_Some)
  have inv2: "infer_inv (comp_qvars {|\<alpha>|} ?E \<theta>\<^sub>1 \<rho>\<^sub>1) (snd \<theta>\<^sub>1 \<rho>\<^sub>1) (tsubst \<theta>\<^sub>1 A) V\<^sub>1"
    using res1 by (rule CI(2))
  have T7: "ssubst_env \<theta>\<^sub>2 (sforall_set (comp_qvars {|\<alpha>|} ?E \<theta>\<^sub>1 \<rho>\<^sub>1) (snd \<theta>\<^sub>1 \<rho>\<^sub>1)) \<triangleright>
      App (Var w) (Var w) : tsubst \<theta>\<^sub>2 (tsubst \<theta>\<^sub>1 A)"
    using r2 inv2 by (rule Theorem_7)
  have "smono_env (esubst \<theta>\<^sub>2 (Env fmempty \<rho>'')) \<triangleright> App (Var w) (Var w) : tsubst \<theta>\<^sub>2 (tsubst \<theta>\<^sub>1 A)"
    using T7 unfolding Bs unfolding s1 by (simp only: sforall_set_empty ssubst_env_smono)
  with mono_self_app_untypable show False by blast
qed

text \<open>Theorem 9 is false: the assumptions hold (with \<open>\<tau>\<close> the identity), infer has a run, and
  every run fails.\<close>

theorem Theorem_9_fails:
  assumes px: "x |\<in>| pvar \<rho>\<^sub>0"
    and inv: "infer_inv {|\<alpha>|} (\<lbrace>x : TVar \<alpha>\<rbrace> Env fmempty \<rho>\<^sub>0) (TVar \<delta> \<rightarrow> TVar \<delta>) V"
  shows "ssubst_env id_subst (sforall_set {|\<alpha>|} (\<lbrace>x : TVar \<alpha>\<rbrace> Env fmempty \<rho>\<^sub>0)) \<triangleright>
      Comp (App (Var w) (Var w)) (Var x) : tsubst id_subst (TVar \<delta> \<rightarrow> TVar \<delta>)"
    and "valid_subst id_subst" and "\<forall>\<beta> \<in> fset {|\<alpha>|}. Inl \<beta> \<notin> svar id_subst"
    and "\<exists>r. infer {|\<alpha>|} (\<lbrace>x : TVar \<alpha>\<rbrace> Env fmempty \<rho>\<^sub>0) (Comp (App (Var w) (Var w)) (Var x))
      (TVar \<delta> \<rightarrow> TVar \<delta>) V r"
    and "infer {|\<alpha>|} (\<lbrace>x : TVar \<alpha>\<rbrace> Env fmempty \<rho>\<^sub>0) (Comp (App (Var w) (Var w)) (Var x))
      (TVar \<delta> \<rightarrow> TVar \<delta>) V r \<Longrightarrow> r = None"
proof -
  have idle: "ssubst_env id_subst \<epsilon> = \<epsilon>" for \<epsilon>
    by (rule ssubst_env_idle) simp
  show "ssubst_env id_subst (sforall_set {|\<alpha>|} (\<lbrace>x : TVar \<alpha>\<rbrace> Env fmempty \<rho>\<^sub>0)) \<triangleright>
      Comp (App (Var w) (Var w)) (Var x) : tsubst id_subst (TVar \<delta> \<rightarrow> TVar \<delta>)"
    using G39_typing[OF px] by (simp only: idle tsubst_id)
  show "valid_subst id_subst" by simp
  show "\<forall>\<beta> \<in> fset {|\<alpha>|}. Inl \<beta> \<notin> svar id_subst" by (simp add: svar_def sdom_def id_subst_def)
  show "\<exists>r. infer {|\<alpha>|} (\<lbrace>x : TVar \<alpha>\<rbrace> Env fmempty \<rho>\<^sub>0) (Comp (App (Var w) (Var w)) (Var x))
      (TVar \<delta> \<rightarrow> TVar \<delta>) V r"
    using inv by (rule Theorem_6)
  show "r = None" if "infer {|\<alpha>|} (\<lbrace>x : TVar \<alpha>\<rbrace> Env fmempty \<rho>\<^sub>0) (Comp (App (Var w) (Var w)) (Var x))
      (TVar \<delta> \<rightarrow> TVar \<delta>) V r"
    using px inv that by (rule G39_infer_fails)
qed

text \<open>An instance: the first claim of Theorem 9 (infer terminates successfully) does not hold for
  all inputs that satisfy its assumptions.\<close>

corollary Theorem_9_false:
  "\<not> (\<forall>As E M A V \<tau>. infer_inv As E A V \<longrightarrow> valid_subst \<tau> \<longrightarrow> (\<forall>\<beta> \<in> fset As. Inl \<beta> \<notin> svar \<tau>) \<longrightarrow>
      ssubst_env \<tau> (sforall_set As E) \<triangleright> M : tsubst \<tau> A \<longrightarrow> (\<exists>\<theta> V'. infer As E M A V (Some (\<theta>, V'))))"
proof
  let ?\<rho> = "EVar {|0|} 0"
  let ?E = "\<lbrace>0 : TVar 0\<rbrace> Env fmempty ?\<rho>"
  let ?A = "TVar 1 \<rightarrow> TVar 1"
  let ?V = "{|Inl 0, Inl 1, Inr ?\<rho>|} :: (tvar + evar) fset"
  let ?M = "Comp (App (Var 1) (Var 1)) (Var 0)"
  have px: "(0::var) |\<in>| pvar ?\<rho>" by simp
  have inv: "infer_inv {|0|} ?E ?A ?V" by (auto simp: infer_inv_def valid_single_env ftv_single_env)
  have T: "ssubst_env id_subst (sforall_set {|0|} ?E) \<triangleright> ?M : tsubst id_subst ?A"
    by (rule Theorem_9_fails(1)[OF px inv])
  have v: "valid_subst id_subst" by simp
  have As: "\<forall>\<beta> \<in> fset {|0|}. Inl \<beta> \<notin> svar id_subst" by (rule Theorem_9_fails(3)[OF px inv])
  assume H: "\<forall>As E M A V \<tau>. infer_inv As E A V \<longrightarrow> valid_subst \<tau> \<longrightarrow> (\<forall>\<beta> \<in> fset As. Inl \<beta> \<notin> svar \<tau>) \<longrightarrow>
      ssubst_env \<tau> (sforall_set As E) \<triangleright> M : tsubst \<tau> A \<longrightarrow> (\<exists>\<theta> V'. infer As E M A V (Some (\<theta>, V')))"
  from H[rule_format, OF inv v As[rule_format] T] obtain \<theta> V' where "infer {|0|} ?E ?M ?A ?V (Some (\<theta>, V'))"
    by blast
  then have "Some (\<theta>, V') = None" by (rule Theorem_9_fails(5)[OF px inv])
  then show False by simp
qed

text \<open>The counterexample of note G40 for Theorem 10: \<open>\<Gamma> = {x : \<forall>\<alpha>.\<alpha>}\<rho>\<^sub>0\<close> is \<open>dist(\<forall>\<alpha>.E)\<close>, so
  \<open>\<Gamma> \<turnstile> M : A\<close> by Lemma 4, and \<open>collect(\<Gamma>)\<close> and \<open>\<forall>\<alpha>.E\<close> have the same instances (they are equal up
  to the renaming of the bound variable, note G24).  The call of Theorem 10 for this \<open>\<Gamma>\<close> is the
  call of Theorem 9 above, which fails.\<close>

theorem Theorem_10_fails:
  assumes px: "x |\<in>| pvar \<rho>\<^sub>0"
    and inv: "infer_inv {|\<alpha>|} (\<lbrace>x : TVar \<alpha>\<rbrace> Env fmempty \<rho>\<^sub>0) (TVar \<delta> \<rightarrow> TVar \<delta>) V"
  shows "EP (fmupd x (SBnd \<alpha>) fmempty) \<rho>\<^sub>0 \<turnstile> Comp (App (Var w) (Var w)) (Var x) :
      ug (smono (TVar \<delta> \<rightarrow> TVar \<delta>))"
    and "qcollect (EP (fmupd x (SBnd \<alpha>) fmempty) \<rho>\<^sub>0) \<preceq>\<^sub>e sforall_set {|\<alpha>|} (\<lbrace>x : TVar \<alpha>\<rbrace> Env fmempty \<rho>\<^sub>0)"
    and "sforall_set {|\<alpha>|} (\<lbrace>x : TVar \<alpha>\<rbrace> Env fmempty \<rho>\<^sub>0) \<preceq>\<^sub>e qcollect (EP (fmupd x (SBnd \<alpha>) fmempty) \<rho>\<^sub>0)"
    and "infer {|\<alpha>|} (\<lbrace>x : TVar \<alpha>\<rbrace> Env fmempty \<rho>\<^sub>0) (Comp (App (Var w) (Var w)) (Var x))
      (TVar \<delta> \<rightarrow> TVar \<delta>) V r \<Longrightarrow> r = None"
proof -
  let ?E = "\<lbrace>x : TVar \<alpha>\<rbrace> Env fmempty \<rho>\<^sub>0"
  have \<epsilon>: "sforall_set {|\<alpha>|} ?E = SE (fmupd x (SBnd \<alpha>) fmempty) \<rho>\<^sub>0"
    by (simp add: sforall_set_def fmmap_fmupd)
  show "EP (fmupd x (SBnd \<alpha>) fmempty) \<rho>\<^sub>0 \<turnstile> Comp (App (Var w) (Var w)) (Var x) :
      ug (smono (TVar \<delta> \<rightarrow> TVar \<delta>))"
    using Lemma_4[OF G39_typing[OF px, of \<alpha> w \<delta>]] by (simp only: \<epsilon> dist.simps)
  have i1: "sinsts_env (sforall_set {|\<alpha>|} ?E) = {\<lbrace>x : T\<rbrace> Env fmempty \<rho>\<^sub>0 | T. valid_ty T}"
  proof -
    have "sinst_env f (SE (fmupd x (SBnd \<alpha>) fmempty) \<rho>\<^sub>0) = \<lbrace>x : f \<alpha>\<rbrace> Env fmempty \<rho>\<^sub>0" for f
      by (simp add: fmmap_fmupd)
    then show ?thesis unfolding \<epsilon> sinsts_env_def by (auto intro: exI[of _ "\<lambda>_. _"])
  qed
  have i2: "sinsts_env (qcollect (EP (fmupd x (SBnd \<alpha>) fmempty) \<rho>\<^sub>0)) = {\<lbrace>x : T\<rbrace> Env fmempty \<rho>\<^sub>0 | T. valid_ty T}"
  proof -
    have "sinst_env f (qcollect (EP (fmupd x (SBnd \<alpha>) fmempty) \<rho>\<^sub>0)) = \<lbrace>x : f (prod_encode (x, \<alpha>))\<rbrace> Env fmempty \<rho>\<^sub>0"
      for f by (simp add: fmmap_keys_fmupd' fmmap_fmupd)
    then show ?thesis unfolding sinsts_env_def by (auto intro: exI[of _ "\<lambda>_. _"])
  qed
  show "qcollect (EP (fmupd x (SBnd \<alpha>) fmempty) \<rho>\<^sub>0) \<preceq>\<^sub>e sforall_set {|\<alpha>|} ?E"
    and "sforall_set {|\<alpha>|} ?E \<preceq>\<^sub>e qcollect (EP (fmupd x (SBnd \<alpha>) fmempty) \<rho>\<^sub>0)"
    unfolding gen_inst_env_iff i1 i2 by simp_all
  show "r = None" if "infer {|\<alpha>|} ?E (Comp (App (Var w) (Var w)) (Var x)) (TVar \<delta> \<rightarrow> TVar \<delta>) V r"
    using px inv that by (rule G39_infer_fails)
qed

text \<open>An instance: the first claim of Theorem 10 (infer terminates successfully) does not hold
  for all inputs that satisfy its assumptions (in the form of \<open>Theorem_10_comp_free\<close> below,
  without the restriction on the term).\<close>

corollary Theorem_10_false:
  "\<not> (\<forall>M \<Gamma> As E A V \<tau>. epsubst \<tau> \<Gamma> \<turnstile> M : ug (smono (tsubst \<tau> A)) \<longrightarrow>
      sforall_set As E \<preceq>\<^sub>e qcollect \<Gamma> \<longrightarrow> infer_inv As E A V \<longrightarrow> valid_subst \<tau> \<longrightarrow>
      (\<forall>\<beta> \<in> fset As. Inl \<beta> \<notin> svar \<tau>) \<longrightarrow> (\<exists>\<theta> V'. infer As E M A V (Some (\<theta>, V'))))"
proof
  let ?\<rho> = "EVar {|0|} 0"
  let ?E = "\<lbrace>0 : TVar 0\<rbrace> Env fmempty ?\<rho>"
  let ?A = "TVar 1 \<rightarrow> TVar 1"
  let ?V = "{|Inl 0, Inl 1, Inr ?\<rho>|} :: (tvar + evar) fset"
  let ?M = "Comp (App (Var 1) (Var 1)) (Var 0)"
  let ?\<Gamma> = "EP (fmupd 0 (SBnd 0) fmempty) ?\<rho>"
  have px: "(0::var) |\<in>| pvar ?\<rho>" by simp
  have inv: "infer_inv {|0|} ?E ?A ?V" by (auto simp: infer_inv_def valid_single_env ftv_single_env)
  note F1 = Theorem_10_fails(1)[OF px inv, where w = 1]
  note F3 = Theorem_10_fails(3)[OF px inv]
  note F4 = Theorem_10_fails(4)[OF px inv, where w = 1]
  have ty: "epsubst id_subst ?\<Gamma> \<turnstile> ?M : ug (smono (tsubst id_subst ?A))"
    using F1 by (simp only: epsubst_id tsubst_id)
  have As: "\<forall>\<beta> \<in> fset {|0|}. Inl \<beta> \<notin> svar id_subst" by (simp add: svar_def sdom_def id_subst_def)
  assume H: "\<forall>M \<Gamma> As E A V \<tau>. epsubst \<tau> \<Gamma> \<turnstile> M : ug (smono (tsubst \<tau> A)) \<longrightarrow>
      sforall_set As E \<preceq>\<^sub>e qcollect \<Gamma> \<longrightarrow> infer_inv As E A V \<longrightarrow> valid_subst \<tau> \<longrightarrow>
      (\<forall>\<beta> \<in> fset As. Inl \<beta> \<notin> svar \<tau>) \<longrightarrow> (\<exists>\<theta> V'. infer As E M A V (Some (\<theta>, V')))"
  from H[rule_format, OF ty F3 inv valid_id_subst As[rule_format]]
  obtain \<theta> V' where "infer {|0|} ?E ?M ?A ?V (Some (\<theta>, V'))" by blast
  then have "Some (\<theta>, V') = None" by (rule F4)
  then show False by simp
qed

subsection \<open>Theorem 9 for terms without environment composition: facts\<close>

text \<open>Formalization only (option (P1) of note G39).  The counterexample needs the case
  \<open>M \<circ> N\<close>; for terms without it, Theorem 9 holds.  The proof follows the paper: the given
  typing gives a unifier or a substitution for the recursive calls, and the substitution
  \<open>\<mu>\<close> of the conclusion is built from those of the calls.  The type variables \<open>\<alpha>\<^sub>i\<close> may occur in
  the intermediate types of the rules App and Extn; they are first renamed to fresh ones by
  Lemma 8 (note G39).\<close>

primrec comp_free :: "trm \<Rightarrow> bool" where
  "comp_free (Var x) = True"
| "comp_free (Lam x M) = comp_free M"
| "comp_free (App M N) = (comp_free M \<and> comp_free N)"
| "comp_free Id = True"
| "comp_free (Extn M x N) = (comp_free M \<and> comp_free N)"
| "comp_free (Comp M N) = False"

text \<open>Merging two substitutions: \<open>\<mu>\<close> on \<open>S\<close> and \<open>\<nu>\<close> elsewhere.\<close>

definition smerge :: "subst \<Rightarrow> subst \<Rightarrow> (tvar + evar) set \<Rightarrow> subst" where
  "smerge \<mu> \<nu> S = (\<lambda>\<beta>. if Inl \<beta> \<in> S then fst \<mu> \<beta> else fst \<nu> \<beta>, \<lambda>\<rho>. if Inr \<rho> \<in> S then snd \<mu> \<rho> else snd \<nu> \<rho>)"

lemma vimg_smerge: "vimg (smerge \<mu> \<nu> S) w = (if w \<in> S then vimg \<mu> w else vimg \<nu> w)"
  by (cases w) (simp_all add: smerge_def)

lemma valid_smerge:
  assumes "valid_subst \<mu>" and "valid_subst \<nu>"
  shows "valid_subst (smerge \<mu> \<nu> S)"
proof -
  have "sdom (smerge \<mu> \<nu> S) \<subseteq> sdom \<mu> \<union> sdom \<nu>"
    by (auto simp: sdom_def smerge_def split: if_splits)
  moreover have "finite (sdom \<mu> \<union> sdom \<nu>)" using assms by (simp add: valid_substD(5))
  ultimately have "finite (sdom (smerge \<mu> \<nu> S))" by (rule finite_subset)
  then show ?thesis using assms by (auto simp: valid_subst_def smerge_def)
qed

lemma valid_vimg: "valid_subst \<theta> \<Longrightarrow> valid_ty (vimg \<theta> v)"
  by (cases v) (simp_all add: valid_substD(1,2))

lemma sagree_tsubst: "\<forall>w \<in> ftv T. vimg \<theta> w = vimg \<tau> w \<Longrightarrow> tsubst \<theta> T = tsubst \<tau> T"
  by (rule tsubst_cong) (simp add: sagree_vimg)

lemma sagree_esubst: "\<forall>w \<in> ftv_env E. vimg \<theta> w = vimg \<tau> w \<Longrightarrow> esubst \<theta> E = esubst \<tau> E"
  by (rule esubst_cong) (simp add: sagree_vimg)

text \<open>Extending \<open>\<mu>\<close> to variables that \<open>\<theta>\<close> does not touch.\<close>

lemma mg_extend:
  assumes mg: "\<forall>v \<in> X. vimg \<tau> v = tsubst \<mu> (vimg \<theta> v)" and Z: "\<forall>v \<in> Z. v \<notin> svar \<theta>"
    and v\<mu>: "valid_subst \<mu>" and v\<tau>: "valid_subst \<tau>"
  obtains \<mu>' where "valid_subst \<mu>'" and "\<forall>v \<in> X \<union> Z. vimg \<tau> v = tsubst \<mu>' (vimg \<theta> v)"
proof -
  let ?Y = "\<Union>v \<in> X. ftv (vimg \<theta> v)"
  let ?\<mu>' = "smerge \<mu> \<tau> ?Y"
  have v: "valid_subst ?\<mu>'" using v\<mu> v\<tau> by (rule valid_smerge)
  have "vimg \<tau> v = tsubst ?\<mu>' (vimg \<theta> v)" if vXZ: "v \<in> X \<union> Z" for v
  proof (cases "v \<in> X")
    case True
    have "tsubst ?\<mu>' (vimg \<theta> v) = tsubst \<mu> (vimg \<theta> v)"
      by (rule sagree_tsubst) (use True in \<open>auto simp: vimg_smerge\<close>)
    with mg True show ?thesis by simp
  next
    case False
    with vXZ have vZ: "v \<in> Z" by blast
    then have ns: "v \<notin> svar \<theta>" using Z by blast
    then have "v \<notin> sdom \<theta>" using sdom_subset_svar by blast
    then have vt: "vimg \<theta> v = var_ty v" by (simp add: in_sdom_vimg)
    have "v \<notin> ?Y"
    proof
      assume "v \<in> ?Y"
      then obtain u where u: "u \<in> X" and vu: "v \<in> ftv (vimg \<theta> u)" by blast
      have "ftv (vimg \<theta> u) \<subseteq> insert u (svar \<theta>)" by (rule ftv_vimg_svar)
      with vu u False ns show False by blast
    qed
    then show ?thesis using vt by (simp add: vimg_smerge)
  qed
  then have "\<forall>v \<in> X \<union> Z. vimg \<tau> v = tsubst ?\<mu>' (vimg \<theta> v)" by blast
  with v show ?thesis by (rule that)
qed

text \<open>Restricting \<open>\<mu>\<close> to the variables of the images, so that it does not introduce the
  quantified variables.\<close>

lemma mg_restrict:
  assumes mg: "\<forall>v \<in> X. vimg \<tau> v = tsubst \<mu> (vimg \<theta> v)" and v\<mu>: "valid_subst \<mu>"
    and v\<theta>: "valid_subst \<theta>"
    and A\<tau>: "\<forall>v \<in> X. \<forall>\<alpha> \<in> fset As. Inl \<alpha> \<notin> ftv (vimg \<tau> v)"
    and A\<theta>: "\<forall>v \<in> X. \<forall>\<alpha> \<in> fset As. Inl \<alpha> \<notin> ftv (vimg \<theta> v)"
  obtains \<mu>' where "valid_subst \<mu>'" and "\<forall>v \<in> X. vimg \<tau> v = tsubst \<mu>' (vimg \<theta> v)"
    and "\<forall>\<alpha> \<in> fset As. Inl \<alpha> \<notin> svar \<mu>'"
    and "\<forall>w. w \<notin> (\<Union>v \<in> X. ftv (vimg \<theta> v)) \<longrightarrow> vimg \<mu>' w = var_ty w"
proof -
  let ?Y = "\<Union>v \<in> X. ftv (vimg \<theta> v)"
  let ?\<mu>' = "srestrict \<mu> ?Y"
  have v: "valid_subst ?\<mu>'" using v\<mu> by (rule valid_srestrict)
  have m: "\<forall>v \<in> X. vimg \<tau> v = tsubst ?\<mu>' (vimg \<theta> v)"
  proof
    fix v
    assume vX: "v \<in> X"
    have "tsubst ?\<mu>' (vimg \<theta> v) = tsubst \<mu> (vimg \<theta> v)"
      by (rule sagree_tsubst) (use vX in \<open>auto simp: vimg_srestrict\<close>)
    with mg vX show "vimg \<tau> v = tsubst ?\<mu>' (vimg \<theta> v)" by simp
  qed
  have s: "\<forall>\<alpha> \<in> fset As. Inl \<alpha> \<notin> svar ?\<mu>'"
  proof (intro ballI notI)
    fix \<alpha>
    assume \<alpha>: "\<alpha> \<in> fset As" and \<alpha>s: "Inl \<alpha> \<in> svar ?\<mu>'"
    then obtain w where w: "w \<in> sdom ?\<mu>'" and \<alpha>w: "Inl \<alpha> = w \<or> Inl \<alpha> \<in> ftv (vimg ?\<mu>' w)"
      by (auto simp: svar_def)
    have wY: "w \<in> ?Y" using w by (simp add: sdom_srestrict)
    then obtain v where vX: "v \<in> X" and wv: "w \<in> ftv (vimg \<theta> v)" by blast
    show False
    proof (cases "Inl \<alpha> = w")
      case True
      with wv A\<theta> vX \<alpha> show False by blast
    next
      case False
      with \<alpha>w wY have \<alpha>\<mu>: "Inl \<alpha> \<in> ftv (vimg \<mu> w)" by (simp add: vimg_srestrict)
      have "ftv (vimg \<mu> w) \<subseteq> ftv (tsubst \<mu> (vimg \<theta> v))"
        using v\<mu> valid_vimg[OF v\<theta>] wv by (rule ftv_vimg_tsubst)
      moreover have "tsubst \<mu> (vimg \<theta> v) = vimg \<tau> v" using mg vX by simp
      ultimately show False using \<alpha>\<mu> A\<tau> vX \<alpha> by auto
    qed
  qed
  have i: "\<forall>w. w \<notin> ?Y \<longrightarrow> vimg ?\<mu>' w = var_ty w" by (simp add: vimg_srestrict)
  from v m s i show ?thesis by (rule that)
qed

text \<open>Composing the substitutions of two calls.\<close>

lemma mg_compose:
  assumes m1: "\<forall>v \<in> X. vimg \<tau> v = tsubst \<mu>\<^sub>1 (vimg \<theta>\<^sub>1 v)"
    and m2: "\<forall>w \<in> X\<^sub>2. vimg \<mu>\<^sub>1 w = tsubst \<mu>\<^sub>2 (vimg \<theta>\<^sub>2 w)"
    and cover: "\<forall>v \<in> X. \<forall>w \<in> ftv (vimg \<theta>\<^sub>1 v). w \<in> X\<^sub>2 \<or> w \<notin> svar \<theta>\<^sub>2"
    and v1: "valid_subst \<mu>\<^sub>1" and v2: "valid_subst \<mu>\<^sub>2"
  obtains \<mu> where "valid_subst \<mu>" and "\<forall>v \<in> X. vimg \<tau> v = tsubst \<mu> (vimg (\<theta>\<^sub>1 \<circ>\<^sub>s \<theta>\<^sub>2) v)"
proof -
  let ?S = "X\<^sub>2 \<union> svar \<theta>\<^sub>2"
  let ?\<mu> = "smerge \<mu>\<^sub>2 \<mu>\<^sub>1 ?S"
  have v: "valid_subst ?\<mu>" using v2 v1 by (rule valid_smerge)
  have "vimg \<tau> v = tsubst ?\<mu> (vimg (\<theta>\<^sub>1 \<circ>\<^sub>s \<theta>\<^sub>2) v)" if vX: "v \<in> X" for v
  proof -
    have "tsubst ?\<mu> (vimg (\<theta>\<^sub>1 \<circ>\<^sub>s \<theta>\<^sub>2) v) = tsubst (\<theta>\<^sub>2 \<circ>\<^sub>s ?\<mu>) (vimg \<theta>\<^sub>1 v)"
      by (simp add: tsubst_scomp)
    also have "\<dots> = tsubst \<mu>\<^sub>1 (vimg \<theta>\<^sub>1 v)"
    proof (rule sagree_tsubst, intro ballI)
      fix w
      assume w: "w \<in> ftv (vimg \<theta>\<^sub>1 v)"
      show "vimg (\<theta>\<^sub>2 \<circ>\<^sub>s ?\<mu>) w = vimg \<mu>\<^sub>1 w"
      proof (cases "w \<in> X\<^sub>2")
        case True
        have "ftv (vimg \<theta>\<^sub>2 w) \<subseteq> insert w (svar \<theta>\<^sub>2)" by (rule ftv_vimg_svar)
        then have "tsubst ?\<mu> (vimg \<theta>\<^sub>2 w) = tsubst \<mu>\<^sub>2 (vimg \<theta>\<^sub>2 w)"
          by (intro sagree_tsubst) (use True in \<open>auto simp: vimg_smerge\<close>)
        with m2 True show ?thesis by simp
      next
        case False
        with cover vX w have ns: "w \<notin> svar \<theta>\<^sub>2" by blast
        then have "w \<notin> sdom \<theta>\<^sub>2" using sdom_subset_svar by blast
        then have "vimg \<theta>\<^sub>2 w = var_ty w" by (simp add: in_sdom_vimg)
        with False ns show ?thesis by (simp add: vimg_smerge)
      qed
    qed
    also have "\<dots> = vimg \<tau> v" using m1 vX by simp
    finally show ?thesis by simp
  qed
  then have "\<forall>v \<in> X. vimg \<tau> v = tsubst ?\<mu> (vimg (\<theta>\<^sub>1 \<circ>\<^sub>s \<theta>\<^sub>2) v)" by blast
  with v show ?thesis by (rule that)
qed

lemma mg_compose_on:
  assumes m1: "\<forall>v \<in> X. vimg \<tau> v = tsubst \<mu>\<^sub>1 (vimg \<theta>\<^sub>1 v)"
    and m2: "\<forall>w \<in> W. vimg \<mu>\<^sub>1 w = tsubst \<mu>\<^sub>2 (vimg \<theta>\<^sub>2 w)"
    and sub: "\<forall>v \<in> X. ftv (vimg \<theta>\<^sub>1 v) \<subseteq> W"
  shows "\<forall>v \<in> X. vimg \<tau> v = tsubst \<mu>\<^sub>2 (vimg (\<theta>\<^sub>1 \<circ>\<^sub>s \<theta>\<^sub>2) v)"
proof
  fix v
  assume vX: "v \<in> X"
  have "tsubst \<mu>\<^sub>2 (vimg (\<theta>\<^sub>1 \<circ>\<^sub>s \<theta>\<^sub>2) v) = tsubst (\<theta>\<^sub>2 \<circ>\<^sub>s \<mu>\<^sub>2) (vimg \<theta>\<^sub>1 v)" by (simp add: tsubst_scomp)
  also have "\<dots> = tsubst \<mu>\<^sub>1 (vimg \<theta>\<^sub>1 v)"
  proof (rule sagree_tsubst, intro ballI)
    fix w
    assume "w \<in> ftv (vimg \<theta>\<^sub>1 v)"
    then have "w \<in> W" using sub vX by blast
    then show "vimg (\<theta>\<^sub>2 \<circ>\<^sub>s \<mu>\<^sub>2) w = vimg \<mu>\<^sub>1 w" using m2 by simp
  qed
  also have "\<dots> = vimg \<tau> v" using m1 vX by simp
  finally show "vimg \<tau> v = tsubst \<mu>\<^sub>2 (vimg (\<theta>\<^sub>1 \<circ>\<^sub>s \<theta>\<^sub>2) v)" by simp
qed

lemma mg_precompose:
  assumes m: "\<forall>w \<in> X\<^sub>0. vimg \<tau>\<^sub>0 w = tsubst \<mu> (vimg \<theta> w)"
    and sub: "\<forall>v \<in> X. ftv (vimg \<sigma> v) \<subseteq> X\<^sub>0" and eq: "\<forall>v \<in> X. vimg \<tau> v = tsubst \<tau>\<^sub>0 (vimg \<sigma> v)"
  shows "\<forall>v \<in> X. vimg \<tau> v = tsubst \<mu> (vimg (\<sigma> \<circ>\<^sub>s \<theta>) v)"
proof
  fix v
  assume vX: "v \<in> X"
  have "tsubst \<mu> (vimg (\<sigma> \<circ>\<^sub>s \<theta>) v) = tsubst (\<theta> \<circ>\<^sub>s \<mu>) (vimg \<sigma> v)" by (simp add: tsubst_scomp)
  also have "\<dots> = tsubst \<tau>\<^sub>0 (vimg \<sigma> v)"
  proof (rule sagree_tsubst, intro ballI)
    fix w
    assume "w \<in> ftv (vimg \<sigma> v)"
    then have "w \<in> X\<^sub>0" using sub vX by blast
    then show "vimg (\<theta> \<circ>\<^sub>s \<mu>) w = vimg \<tau>\<^sub>0 w" using m by simp
  qed
  also have "\<dots> = vimg \<tau> v" using eq vX by simp
  finally show "vimg \<tau> v = tsubst \<mu> (vimg (\<sigma> \<circ>\<^sub>s \<theta>) v)" by simp
qed

text \<open>The renaming of the quantified variables to fresh ones.\<close>

lemma ftv_tsubst_qsubst_ren:
  "ftv (tsubst (qsubst (fset As) (\<lambda>\<alpha>. TVar (h \<alpha>))) T) \<subseteq>
     (ftv T - Inl ` fset As) \<union> (\<lambda>\<alpha>. Inl (h \<alpha>)) ` fset As"
proof
  fix w
  assume "w \<in> ftv (tsubst (qsubst (fset As) (\<lambda>\<alpha>. TVar (h \<alpha>))) T)"
  then obtain v where v: "v \<in> ftv T" and w: "w \<in> ftv (vimg (qsubst (fset As) (\<lambda>\<alpha>. TVar (h \<alpha>))) v)"
    using ftv_tsubst by blast
  show "w \<in> (ftv T - Inl ` fset As) \<union> (\<lambda>\<alpha>. Inl (h \<alpha>)) ` fset As"
  proof (cases v)
    case (Inl \<alpha>)
    then show ?thesis using v w by (auto simp: qsubst_def split: if_splits)
  next
    case (Inr \<rho>)
    then show ?thesis using v w by (auto simp: qsubst_def)
  qed
qed

lemma As_renaming:
  obtains \<psi> where "valid_subst \<psi>"
    and "\<forall>\<epsilon>. fset As \<inter> Ftv_env \<epsilon> = {} \<longrightarrow> ssubst_env \<psi> \<epsilon> = \<epsilon>"
    and "\<forall>U. (\<forall>\<alpha> \<in> fset As. Inl \<alpha> \<notin> ftv U) \<longrightarrow> tsubst \<psi> U = U"
    and "\<forall>C. \<forall>\<alpha> \<in> fset As. Inl \<alpha> \<notin> ftv (tsubst \<psi> C)"
proof -
  let ?h = "fresh_tvar (fset As)"
  let ?\<psi> = "qsubst (fset As) (\<lambda>\<alpha>. TVar (?h \<alpha>))"
  have v: "valid_subst ?\<psi>" by (rule valid_qsubst_ren)
  have e: "ssubst_env ?\<psi> \<epsilon> = \<epsilon>" if "fset As \<inter> Ftv_env \<epsilon> = {}" for \<epsilon>
    using that by (rule qsubst_idle_env)
  have u: "tsubst ?\<psi> U = U" if "\<forall>\<alpha> \<in> fset As. Inl \<alpha> \<notin> ftv U" for U
    using that by (rule tsubst_qsubst_idle)
  have c: "\<forall>\<alpha> \<in> fset As. Inl \<alpha> \<notin> ftv (tsubst ?\<psi> C)" for C
  proof
    fix \<alpha>
    assume \<alpha>: "\<alpha> \<in> fset As"
    have h: "?h \<beta> \<notin> fset As" for \<beta> by (rule fresh_tvar_notin) simp
    show "Inl \<alpha> \<notin> ftv (tsubst ?\<psi> C)"
      using ftv_tsubst_qsubst_ren[of As ?h C] \<alpha> h by auto
  qed
  from v e u c show ?thesis using that by blast
qed

text \<open>A substitution that agrees with \<open>\<tau>\<close> on the used variables and maps \<open>\<alpha>'\<^sub>i\<close> to the
  instance \<open>f(\<alpha>\<^sub>i)\<close> takes \<open>E[\<alpha>\<^sub>i := \<alpha>'\<^sub>i]\<close> to that instance of \<open>(\<forall>\<alpha>\<^sub>1\<dots>\<forall>\<alpha>\<^sub>n.E)\<tau>\<close>.\<close>

lemma rename_unifier_esubst:
  assumes As\<tau>: "\<forall>\<alpha> \<in> fset As. Inl \<alpha> \<notin> svar \<tau>" and inj: "inj_on h (fset As)"
    and hV: "\<forall>\<alpha> \<in> fset As. Inl (h \<alpha>) |\<notin>| V" and EV: "ftv_env E \<subseteq> fset V"
    and g: "\<forall>\<alpha> \<in> fset As. fst \<tau>' (h \<alpha>) = f \<alpha>" and agree: "\<forall>v \<in> fset V. vimg \<tau>' v = vimg \<tau> v"
  shows "esubst \<tau>' (esubst (qsubst (fset As) (\<lambda>\<alpha>. TVar (h \<alpha>))) E) = sinst_env f (sforall_set As (esubst \<tau> E))"
proof -
  let ?q = "qsubst (fset As) (\<lambda>\<alpha>. TVar (h \<alpha>))"
  have "esubst \<tau>' (esubst ?q E) = esubst (?q \<circ>\<^sub>s \<tau>') E" by (simp add: esubst_scomp)
  also have "\<dots> = esubst (\<tau> \<circ>\<^sub>s qsubst (fset As) f) E"
  proof (rule sagree_esubst, intro ballI)
    fix v
    assume vE: "v \<in> ftv_env E"
    then have vV: "v \<in> fset V" using EV by blast
    show "vimg (?q \<circ>\<^sub>s \<tau>') v = vimg (\<tau> \<circ>\<^sub>s qsubst (fset As) f) v"
    proof (cases v)
      case (Inl \<alpha>)
      show ?thesis
      proof (cases "\<alpha> \<in> fset As")
        case True
        then have "Inl \<alpha> \<notin> sdom \<tau>" using As\<tau> sdom_subset_svar by blast
        then have "fst \<tau> \<alpha> = TVar \<alpha>" by (simp add: in_sdom_vimg)
        then show ?thesis using Inl True g by (simp add: qsubst_def)
      next
        case False
        have "\<forall>\<beta> \<in> fset As. Inl \<beta> \<notin> ftv (fst \<tau> \<alpha>)" using ftv_fst_svar[of \<tau> \<alpha>] As\<tau> False by auto
        then have "tsubst (qsubst (fset As) f) (fst \<tau> \<alpha>) = fst \<tau> \<alpha>" by (rule tsubst_qsubst_idle)
        moreover have "fst \<tau>' \<alpha> = fst \<tau> \<alpha>" using agree vV Inl by (metis vimg_simps(1))
        ultimately show ?thesis using Inl False by (simp add: qsubst_def)
      qed
    next
      case (Inr \<rho>)
      have "\<forall>\<beta> \<in> fset As. Inl \<beta> \<notin> ftv (TEnv (snd \<tau> \<rho>))" using ftv_snd_svar[of \<tau> \<rho>] As\<tau> by auto
      then have "tsubst (qsubst (fset As) f) (TEnv (snd \<tau> \<rho>)) = TEnv (snd \<tau> \<rho>)" by (rule tsubst_qsubst_idle)
      moreover have "snd \<tau>' \<rho> = snd \<tau> \<rho>" using agree vV Inr by (metis ty.inject(2) vimg_simps(2))
      ultimately show ?thesis using Inr by (simp add: qsubst_def)
    qed
  qed
  also have "\<dots> = sinst_env f (sforall_set As (esubst \<tau> E))"
    by (simp add: esubst_scomp sinst_env_sforall_set)
  finally show ?thesis .
qed

lemma valid_subst_snd_upd:
  assumes "valid_subst \<theta>" and "valid_env F" and "edom F |\<inter>| pvar \<rho> = {||}"
    and "pvar \<rho> |\<subseteq>| pvar (erow F)"
  shows "valid_subst (fst \<theta>, (snd \<theta>)(\<rho> := F))"
proof -
  have "sdom (fst \<theta>, (snd \<theta>)(\<rho> := F)) \<subseteq> insert (Inr \<rho>) (sdom \<theta>)"
    by (auto simp: sdom_def split: if_splits)
  moreover have "finite (insert (Inr \<rho>) (sdom \<theta>))" using assms(1) by (simp add: valid_substD(5))
  ultimately have "finite (sdom (fst \<theta>, (snd \<theta>)(\<rho> := F)))" by (rule finite_subset)
  then show ?thesis using assms by (auto simp: valid_subst_def)
qed

text \<open>Inversion of infer for any result.\<close>

lemma infer_VarE_gen:
  assumes "infer As E (Var x) A V r"
  obtains h \<rho> where "inj_on h (fset As)" "\<forall>\<alpha> \<in> fset As. Inl (h \<alpha>) |\<notin>| V" "Inr \<rho> |\<notin>| V"
    "pvar \<rho> = {|x|}"
    "unify (TEnv (esubst (qsubst (fset As) (\<lambda>\<alpha>. TVar (h \<alpha>))) E)) (TEnv (\<lbrace>x : A\<rbrace> Env fmempty \<rho>))
      (finsert (Inr \<rho>) (V |\<union>| (\<lambda>\<alpha>. Inl (h \<alpha>)) |`| As)) r"
proof -
  from assms have "\<exists>h \<rho>. inj_on h (fset As) \<and> (\<forall>\<alpha> \<in> fset As. Inl (h \<alpha>) |\<notin>| V) \<and> Inr \<rho> |\<notin>| V \<and>
      pvar \<rho> = {|x|} \<and>
      unify (TEnv (esubst (qsubst (fset As) (\<lambda>\<alpha>. TVar (h \<alpha>))) E)) (TEnv (\<lbrace>x : A\<rbrace> Env fmempty \<rho>))
        (finsert (Inr \<rho>) (V |\<union>| (\<lambda>\<alpha>. Inl (h \<alpha>)) |`| As)) r"
    by (cases rule: infer.cases) (auto simp del: split_paired_Ex split_paired_All)
  then show ?thesis using that by blast
qed

lemma infer_IdE_gen:
  assumes "infer As E Id A V r"
  obtains h where "inj_on h (fset As)" "\<forall>\<alpha> \<in> fset As. Inl (h \<alpha>) |\<notin>| V"
    "unify (TEnv (esubst (qsubst (fset As) (\<lambda>\<alpha>. TVar (h \<alpha>))) E)) A (V |\<union>| (\<lambda>\<alpha>. Inl (h \<alpha>)) |`| As) r"
proof -
  from assms have "\<exists>h. inj_on h (fset As) \<and> (\<forall>\<alpha> \<in> fset As. Inl (h \<alpha>) |\<notin>| V) \<and>
      unify (TEnv (esubst (qsubst (fset As) (\<lambda>\<alpha>. TVar (h \<alpha>))) E)) A (V |\<union>| (\<lambda>\<alpha>. Inl (h \<alpha>)) |`| As) r"
    by (cases rule: infer.cases) (auto simp del: split_paired_Ex split_paired_All)
  then show ?thesis using that by blast
qed

lemma infer_AppE_gen:
  assumes "infer As E (App M N) B V r"
  obtains \<alpha> r1 where "Inl \<alpha> |\<notin>| V" "infer As E M (TVar \<alpha> \<rightarrow> B) (finsert (Inl \<alpha>) V) r1"
    "r1 = None \<longrightarrow> r = None"
    "\<forall>\<theta>\<^sub>1 V\<^sub>1. r1 = Some (\<theta>\<^sub>1, V\<^sub>1) \<longrightarrow> (\<exists>r2. infer As (esubst \<theta>\<^sub>1 E) N (fst \<theta>\<^sub>1 \<alpha>) V\<^sub>1 r2 \<and>
       r = map_option (\<lambda>(\<theta>\<^sub>2, V\<^sub>2). (\<theta>\<^sub>1 \<circ>\<^sub>s \<theta>\<^sub>2, V\<^sub>2)) r2)"
proof -
  from assms have "\<exists>\<alpha> r1. Inl \<alpha> |\<notin>| V \<and> infer As E M (TVar \<alpha> \<rightarrow> B) (finsert (Inl \<alpha>) V) r1 \<and>
      (r1 = None \<longrightarrow> r = None) \<and>
      (\<forall>\<theta>\<^sub>1 V\<^sub>1. r1 = Some (\<theta>\<^sub>1, V\<^sub>1) \<longrightarrow> (\<exists>r2. infer As (esubst \<theta>\<^sub>1 E) N (fst \<theta>\<^sub>1 \<alpha>) V\<^sub>1 r2 \<and>
         r = map_option (\<lambda>(\<theta>\<^sub>2, V\<^sub>2). (\<theta>\<^sub>1 \<circ>\<^sub>s \<theta>\<^sub>2, V\<^sub>2)) r2))"
    by (cases rule: infer.cases) (auto simp del: split_paired_Ex split_paired_All)
  then show ?thesis using that by blast
qed

lemma infer_LamE_bound:
  assumes "infer As E (Lam x M) C V r" and "elookup E x = Some A\<^sub>0"
  obtains \<alpha> \<beta> r1 where "Inl \<alpha> |\<notin>| V" "Inl \<beta> |\<notin>| V" "\<alpha> \<noteq> \<beta>"
    "infer As (\<lbrace>x : TVar \<alpha>\<rbrace> env_drop x E) M (TVar \<beta>) (finsert (Inl \<alpha>) (finsert (Inl \<beta>) V)) r1"
    "r1 = None \<longrightarrow> r = None"
    "\<forall>\<theta>\<^sub>1 V\<^sub>1. r1 = Some (\<theta>\<^sub>1, V\<^sub>1) \<longrightarrow> (\<exists>r2. unify (tsubst \<theta>\<^sub>1 C) (tsubst \<theta>\<^sub>1 (TVar \<alpha> \<rightarrow> TVar \<beta>)) V\<^sub>1 r2 \<and>
       r = map_option (\<lambda>(\<theta>\<^sub>2, V\<^sub>2). (\<theta>\<^sub>1 \<circ>\<^sub>s \<theta>\<^sub>2, V\<^sub>2)) r2)"
proof -
  from assms have "\<exists>\<alpha> \<beta> r1. Inl \<alpha> |\<notin>| V \<and> Inl \<beta> |\<notin>| V \<and> \<alpha> \<noteq> \<beta> \<and>
      infer As (\<lbrace>x : TVar \<alpha>\<rbrace> env_drop x E) M (TVar \<beta>) (finsert (Inl \<alpha>) (finsert (Inl \<beta>) V)) r1 \<and>
      (r1 = None \<longrightarrow> r = None) \<and>
      (\<forall>\<theta>\<^sub>1 V\<^sub>1. r1 = Some (\<theta>\<^sub>1, V\<^sub>1) \<longrightarrow> (\<exists>r2. unify (tsubst \<theta>\<^sub>1 C) (tsubst \<theta>\<^sub>1 (TVar \<alpha> \<rightarrow> TVar \<beta>)) V\<^sub>1 r2 \<and>
         r = map_option (\<lambda>(\<theta>\<^sub>2, V\<^sub>2). (\<theta>\<^sub>1 \<circ>\<^sub>s \<theta>\<^sub>2, V\<^sub>2)) r2))"
    by (cases rule: infer.cases) (auto simp del: split_paired_Ex split_paired_All)
  then show ?thesis using that by blast
qed

lemma infer_LamE_unbound:
  assumes run: "infer As E (Lam x M) C V r" and xn: "elookup E x = None" and xp: "x |\<notin>| pvar (erow E)"
  obtains \<alpha> \<beta> \<gamma> \<rho> r1 where "Inl \<alpha> |\<notin>| V" "Inl \<beta> |\<notin>| V" "Inl \<gamma> |\<notin>| V" "\<alpha> \<noteq> \<beta>" "\<alpha> \<noteq> \<gamma>" "\<beta> \<noteq> \<gamma>"
    "Inr \<rho> |\<notin>| V" "pvar \<rho> = finsert x (pvar (erow E))"
    "infer As (\<lbrace>x : TVar \<alpha>\<rbrace> env_drop x (esubst (esingle (erow E) (\<lbrace>x : TVar \<gamma>\<rbrace> Env fmempty \<rho>)) E)) M
      (TVar \<beta>) (finsert (Inl \<alpha>) (finsert (Inl \<beta>) (finsert (Inl \<gamma>) (finsert (Inr \<rho>) V)))) r1"
    "case r1 of None \<Rightarrow> r = None | Some (\<theta>\<^sub>1, V\<^sub>1) \<Rightarrow> (\<exists>r2.
       unify (tsubst \<theta>\<^sub>1 (tsubst (esingle (erow E) (\<lbrace>x : TVar \<gamma>\<rbrace> Env fmempty \<rho>)) C))
         (tsubst \<theta>\<^sub>1 (TVar \<alpha> \<rightarrow> TVar \<beta>)) V\<^sub>1 r2 \<and>
       r = map_option (\<lambda>(\<theta>\<^sub>2, V\<^sub>2). (esingle (erow E) (\<lbrace>x : TVar \<gamma>\<rbrace> Env fmempty \<rho>) \<circ>\<^sub>s \<theta>\<^sub>1 \<circ>\<^sub>s \<theta>\<^sub>2, V\<^sub>2)) r2)"
  using run
proof (cases rule: infer.cases)
  case (LamU \<alpha> \<beta> \<gamma> \<rho> \<sigma> \<theta>\<^sub>1 V\<^sub>1 r2)
  have \<sigma>d: "\<sigma> = esingle (erow E) (\<lbrace>x : TVar \<gamma>\<rbrace> Env fmempty \<rho>)" using LamU by simp
  have u: "unify (tsubst \<theta>\<^sub>1 (tsubst (esingle (erow E) (\<lbrace>x : TVar \<gamma>\<rbrace> Env fmempty \<rho>)) C))
      (tsubst \<theta>\<^sub>1 (TVar \<alpha> \<rightarrow> TVar \<beta>)) V\<^sub>1 r2"
    using LamU \<sigma>d by simp
  have rr: "r = map_option (\<lambda>(\<theta>\<^sub>2, V\<^sub>2). (esingle (erow E) (\<lbrace>x : TVar \<gamma>\<rbrace> Env fmempty \<rho>) \<circ>\<^sub>s \<theta>\<^sub>1 \<circ>\<^sub>s \<theta>\<^sub>2, V\<^sub>2)) r2"
    using LamU \<sigma>d by simp
  show ?thesis
  proof (rule that[of \<alpha> \<beta> \<gamma> \<rho> "Some (\<theta>\<^sub>1, V\<^sub>1)"])
    show "Inl \<alpha> |\<notin>| V" "Inl \<beta> |\<notin>| V" "Inl \<gamma> |\<notin>| V" "\<alpha> \<noteq> \<beta>" "\<alpha> \<noteq> \<gamma>" "\<beta> \<noteq> \<gamma>" "Inr \<rho> |\<notin>| V"
      "pvar \<rho> = finsert x (pvar (erow E))"
      using LamU by simp_all
    show "infer As (\<lbrace>x : TVar \<alpha>\<rbrace> env_drop x (esubst (esingle (erow E) (\<lbrace>x : TVar \<gamma>\<rbrace> Env fmempty \<rho>)) E)) M
      (TVar \<beta>) (finsert (Inl \<alpha>) (finsert (Inl \<beta>) (finsert (Inl \<gamma>) (finsert (Inr \<rho>) V)))) (Some (\<theta>\<^sub>1, V\<^sub>1))"
      using LamU by simp
    show "case Some (\<theta>\<^sub>1, V\<^sub>1) of None \<Rightarrow> r = None | Some (\<theta>\<^sub>1, V\<^sub>1) \<Rightarrow> (\<exists>r2.
       unify (tsubst \<theta>\<^sub>1 (tsubst (esingle (erow E) (\<lbrace>x : TVar \<gamma>\<rbrace> Env fmempty \<rho>)) C))
         (tsubst \<theta>\<^sub>1 (TVar \<alpha> \<rightarrow> TVar \<beta>)) V\<^sub>1 r2 \<and>
       r = map_option (\<lambda>(\<theta>\<^sub>2, V\<^sub>2). (esingle (erow E) (\<lbrace>x : TVar \<gamma>\<rbrace> Env fmempty \<rho>) \<circ>\<^sub>s \<theta>\<^sub>1 \<circ>\<^sub>s \<theta>\<^sub>2, V\<^sub>2)) r2)"
      using u rr by (simp only: option.case prod.case) blast
  qed
next
  case (LamU_fail \<alpha> \<beta> \<gamma> \<rho> \<sigma>)
  show ?thesis
  proof (rule that[of \<alpha> \<beta> \<gamma> \<rho> None])
    show "Inl \<alpha> |\<notin>| V" "Inl \<beta> |\<notin>| V" "Inl \<gamma> |\<notin>| V" "\<alpha> \<noteq> \<beta>" "\<alpha> \<noteq> \<gamma>" "\<beta> \<noteq> \<gamma>" "Inr \<rho> |\<notin>| V"
      "pvar \<rho> = finsert x (pvar (erow E))"
      using LamU_fail by simp_all
    show "infer As (\<lbrace>x : TVar \<alpha>\<rbrace> env_drop x (esubst (esingle (erow E) (\<lbrace>x : TVar \<gamma>\<rbrace> Env fmempty \<rho>)) E)) M
      (TVar \<beta>) (finsert (Inl \<alpha>) (finsert (Inl \<beta>) (finsert (Inl \<gamma>) (finsert (Inr \<rho>) V)))) None"
      using LamU_fail by simp
    show "case None of None \<Rightarrow> r = None | Some (\<theta>\<^sub>1, V\<^sub>1) \<Rightarrow> (\<exists>r2.
       unify (tsubst \<theta>\<^sub>1 (tsubst (esingle (erow E) (\<lbrace>x : TVar \<gamma>\<rbrace> Env fmempty \<rho>)) C))
         (tsubst \<theta>\<^sub>1 (TVar \<alpha> \<rightarrow> TVar \<beta>)) V\<^sub>1 r2 \<and>
       r = map_option (\<lambda>(\<theta>\<^sub>2, V\<^sub>2). (esingle (erow E) (\<lbrace>x : TVar \<gamma>\<rbrace> Env fmempty \<rho>) \<circ>\<^sub>s \<theta>\<^sub>1 \<circ>\<^sub>s \<theta>\<^sub>2, V\<^sub>2)) r2)"
      using LamU_fail by simp
  qed
qed (use xn xp in simp_all)

lemma infer_ExtnE_gen:
  assumes run: "infer As E (Extn M x N) A V r"
  obtains \<alpha> \<gamma> \<rho> r1 where "Inl \<alpha> |\<notin>| V" "Inl \<gamma> |\<notin>| V" "\<alpha> \<noteq> \<gamma>" "Inr \<rho> |\<notin>| V" "pvar \<rho> = {|x|}"
    "infer As E M (TVar \<alpha>) (finsert (Inl \<alpha>) (finsert (Inl \<gamma>) (finsert (Inr \<rho>) V))) r1"
    "case r1 of None \<Rightarrow> r = None | Some (\<theta>\<^sub>1, V\<^sub>1) \<Rightarrow> (\<exists>r2.
       infer As (esubst \<theta>\<^sub>1 E) N (TEnv (\<lbrace>x : TVar \<gamma>\<rbrace> Env fmempty \<rho>)) V\<^sub>1 r2 \<and>
       (case r2 of None \<Rightarrow> r = None | Some (\<theta>\<^sub>2, V\<^sub>2) \<Rightarrow> (\<exists>r3.
          unify (tsubst \<theta>\<^sub>2 (tsubst \<theta>\<^sub>1 A)) (TEnv (\<lbrace>x : tsubst \<theta>\<^sub>2 (fst \<theta>\<^sub>1 \<alpha>)\<rbrace> snd \<theta>\<^sub>2 \<rho>)) V\<^sub>2 r3 \<and>
          r = map_option (\<lambda>(\<theta>\<^sub>3, V\<^sub>3). (\<theta>\<^sub>1 \<circ>\<^sub>s \<theta>\<^sub>2 \<circ>\<^sub>s \<theta>\<^sub>3, V\<^sub>3)) r3)))"
  using run
proof (cases rule: infer.cases)
  case (Extn \<alpha> \<gamma> \<rho> \<theta>\<^sub>1 V\<^sub>1 \<theta>\<^sub>2 V\<^sub>2 r3)
  show ?thesis
  proof (rule that[of \<alpha> \<gamma> \<rho> "Some (\<theta>\<^sub>1, V\<^sub>1)"])
    show "Inl \<alpha> |\<notin>| V" "Inl \<gamma> |\<notin>| V" "\<alpha> \<noteq> \<gamma>" "Inr \<rho> |\<notin>| V" "pvar \<rho> = {|x|}"
      using Extn by simp_all
    show "infer As E M (TVar \<alpha>) (finsert (Inl \<alpha>) (finsert (Inl \<gamma>) (finsert (Inr \<rho>) V))) (Some (\<theta>\<^sub>1, V\<^sub>1))"
      using Extn by simp
    have h2: "infer As (esubst \<theta>\<^sub>1 E) N (TEnv (\<lbrace>x : TVar \<gamma>\<rbrace> Env fmempty \<rho>)) V\<^sub>1 (Some (\<theta>\<^sub>2, V\<^sub>2)) \<and>
       (case Some (\<theta>\<^sub>2, V\<^sub>2) of None \<Rightarrow> r = None | Some (\<theta>\<^sub>2, V\<^sub>2) \<Rightarrow> (\<exists>r3.
          unify (tsubst \<theta>\<^sub>2 (tsubst \<theta>\<^sub>1 A)) (TEnv (\<lbrace>x : tsubst \<theta>\<^sub>2 (fst \<theta>\<^sub>1 \<alpha>)\<rbrace> snd \<theta>\<^sub>2 \<rho>)) V\<^sub>2 r3 \<and>
          r = map_option (\<lambda>(\<theta>\<^sub>3, V\<^sub>3). (\<theta>\<^sub>1 \<circ>\<^sub>s \<theta>\<^sub>2 \<circ>\<^sub>s \<theta>\<^sub>3, V\<^sub>3)) r3))"
      using Extn by (simp only: option.case prod.case) blast
    show "case Some (\<theta>\<^sub>1, V\<^sub>1) of None \<Rightarrow> r = None | Some (\<theta>\<^sub>1, V\<^sub>1) \<Rightarrow> (\<exists>r2.
       infer As (esubst \<theta>\<^sub>1 E) N (TEnv (\<lbrace>x : TVar \<gamma>\<rbrace> Env fmempty \<rho>)) V\<^sub>1 r2 \<and>
       (case r2 of None \<Rightarrow> r = None | Some (\<theta>\<^sub>2, V\<^sub>2) \<Rightarrow> (\<exists>r3.
          unify (tsubst \<theta>\<^sub>2 (tsubst \<theta>\<^sub>1 A)) (TEnv (\<lbrace>x : tsubst \<theta>\<^sub>2 (fst \<theta>\<^sub>1 \<alpha>)\<rbrace> snd \<theta>\<^sub>2 \<rho>)) V\<^sub>2 r3 \<and>
          r = map_option (\<lambda>(\<theta>\<^sub>3, V\<^sub>3). (\<theta>\<^sub>1 \<circ>\<^sub>s \<theta>\<^sub>2 \<circ>\<^sub>s \<theta>\<^sub>3, V\<^sub>3)) r3)))"
      by (simp only: option.case prod.case, rule exI[of _ "Some (\<theta>\<^sub>2, V\<^sub>2)"], rule h2)
  qed
next
  case (Extn_fail1 \<alpha> \<gamma> \<rho>)
  show ?thesis
  proof (rule that[of \<alpha> \<gamma> \<rho> None])
    show "Inl \<alpha> |\<notin>| V" "Inl \<gamma> |\<notin>| V" "\<alpha> \<noteq> \<gamma>" "Inr \<rho> |\<notin>| V" "pvar \<rho> = {|x|}"
      using Extn_fail1 by simp_all
    show "infer As E M (TVar \<alpha>) (finsert (Inl \<alpha>) (finsert (Inl \<gamma>) (finsert (Inr \<rho>) V))) None"
      using Extn_fail1 by simp
    show "case None of None \<Rightarrow> r = None | Some (\<theta>\<^sub>1, V\<^sub>1) \<Rightarrow> (\<exists>r2.
       infer As (esubst \<theta>\<^sub>1 E) N (TEnv (\<lbrace>x : TVar \<gamma>\<rbrace> Env fmempty \<rho>)) V\<^sub>1 r2 \<and>
       (case r2 of None \<Rightarrow> r = None | Some (\<theta>\<^sub>2, V\<^sub>2) \<Rightarrow> (\<exists>r3.
          unify (tsubst \<theta>\<^sub>2 (tsubst \<theta>\<^sub>1 A)) (TEnv (\<lbrace>x : tsubst \<theta>\<^sub>2 (fst \<theta>\<^sub>1 \<alpha>)\<rbrace> snd \<theta>\<^sub>2 \<rho>)) V\<^sub>2 r3 \<and>
          r = map_option (\<lambda>(\<theta>\<^sub>3, V\<^sub>3). (\<theta>\<^sub>1 \<circ>\<^sub>s \<theta>\<^sub>2 \<circ>\<^sub>s \<theta>\<^sub>3, V\<^sub>3)) r3)))"
      using Extn_fail1 by simp
  qed
next
  case (Extn_fail2 \<alpha> \<gamma> \<rho> \<theta>\<^sub>1 V\<^sub>1)
  show ?thesis
  proof (rule that[of \<alpha> \<gamma> \<rho> "Some (\<theta>\<^sub>1, V\<^sub>1)"])
    show "Inl \<alpha> |\<notin>| V" "Inl \<gamma> |\<notin>| V" "\<alpha> \<noteq> \<gamma>" "Inr \<rho> |\<notin>| V" "pvar \<rho> = {|x|}"
      using Extn_fail2 by simp_all
    show "infer As E M (TVar \<alpha>) (finsert (Inl \<alpha>) (finsert (Inl \<gamma>) (finsert (Inr \<rho>) V))) (Some (\<theta>\<^sub>1, V\<^sub>1))"
      using Extn_fail2 by simp
    have h2: "infer As (esubst \<theta>\<^sub>1 E) N (TEnv (\<lbrace>x : TVar \<gamma>\<rbrace> Env fmempty \<rho>)) V\<^sub>1 None \<and>
       (case None of None \<Rightarrow> r = None | Some (\<theta>\<^sub>2, V\<^sub>2) \<Rightarrow> (\<exists>r3.
          unify (tsubst \<theta>\<^sub>2 (tsubst \<theta>\<^sub>1 A)) (TEnv (\<lbrace>x : tsubst \<theta>\<^sub>2 (fst \<theta>\<^sub>1 \<alpha>)\<rbrace> snd \<theta>\<^sub>2 \<rho>)) V\<^sub>2 r3 \<and>
          r = map_option (\<lambda>(\<theta>\<^sub>3, V\<^sub>3). (\<theta>\<^sub>1 \<circ>\<^sub>s \<theta>\<^sub>2 \<circ>\<^sub>s \<theta>\<^sub>3, V\<^sub>3)) r3))"
      using Extn_fail2 by simp
    show "case Some (\<theta>\<^sub>1, V\<^sub>1) of None \<Rightarrow> r = None | Some (\<theta>\<^sub>1, V\<^sub>1) \<Rightarrow> (\<exists>r2.
       infer As (esubst \<theta>\<^sub>1 E) N (TEnv (\<lbrace>x : TVar \<gamma>\<rbrace> Env fmempty \<rho>)) V\<^sub>1 r2 \<and>
       (case r2 of None \<Rightarrow> r = None | Some (\<theta>\<^sub>2, V\<^sub>2) \<Rightarrow> (\<exists>r3.
          unify (tsubst \<theta>\<^sub>2 (tsubst \<theta>\<^sub>1 A)) (TEnv (\<lbrace>x : tsubst \<theta>\<^sub>2 (fst \<theta>\<^sub>1 \<alpha>)\<rbrace> snd \<theta>\<^sub>2 \<rho>)) V\<^sub>2 r3 \<and>
          r = map_option (\<lambda>(\<theta>\<^sub>3, V\<^sub>3). (\<theta>\<^sub>1 \<circ>\<^sub>s \<theta>\<^sub>2 \<circ>\<^sub>s \<theta>\<^sub>3, V\<^sub>3)) r3)))"
      by (simp only: option.case prod.case, rule exI[of _ None], rule h2)
  qed
qed

text \<open>The statement of Theorem 9 for one term: every run of infer on inputs with the
  assumptions of Definition 25 and a typing of the term succeeds, with a substitution more
  general than the given one on \<open>Ftv(\<forall>\<alpha>\<^sub>1\<dots>\<forall>\<alpha>\<^sub>n.E) \<union> Ftv(A)\<close>.\<close>

definition complete_for :: "trm \<Rightarrow> bool" where
  "complete_for M \<longleftrightarrow> (\<forall>As E A V \<tau> r. infer_inv As E A V \<longrightarrow> valid_subst \<tau> \<longrightarrow>
     (\<forall>\<alpha> \<in> fset As. Inl \<alpha> \<notin> svar \<tau>) \<longrightarrow> sforall_set As (esubst \<tau> E) \<triangleright> M : tsubst \<tau> A \<longrightarrow>
     infer As E M A V r \<longrightarrow>
     (\<exists>\<theta> V' \<mu>. r = Some (\<theta>, V') \<and> valid_subst \<mu> \<and>
        (\<forall>v \<in> (ftv_env E - Inl ` fset As) \<union> ftv A. vimg \<tau> v = tsubst \<mu> (vimg \<theta> v))))"

lemma complete_forD:
  assumes "complete_for M" and "infer_inv As E A V" and "valid_subst \<tau>"
    and "\<forall>\<alpha> \<in> fset As. Inl \<alpha> \<notin> svar \<tau>" and "sforall_set As (esubst \<tau> E) \<triangleright> M : tsubst \<tau> A"
    and "infer As E M A V r"
  obtains \<theta> V' \<mu> where "r = Some (\<theta>, V')" and "valid_subst \<mu>"
    and "\<forall>v \<in> (ftv_env E - Inl ` fset As) \<union> ftv A. vimg \<tau> v = tsubst \<mu> (vimg \<theta> v)"
  using assms unfolding complete_for_def by blast

text \<open>The case \<open>x\<close> (Theorem 9, case (1)): the unifier is \<open>\<tau>\<close> extended by the instance of the
  quantified variables for the renamed ones, and by the rest of \<open>(\<forall>\<alpha>\<^sub>1\<dots>\<forall>\<alpha>\<^sub>n.E)\<tau>\<close> for \<open>\<rho>\<close>.\<close>

lemma complete_Var: "complete_for (Var x)"
  unfolding complete_for_def
proof (intro allI impI)
  fix As E A V \<tau> r
  assume inv: "infer_inv As E A V" and v\<tau>: "valid_subst \<tau>" and As\<tau>: "\<forall>\<alpha> \<in> fset As. Inl \<alpha> \<notin> svar \<tau>"
    and ty: "sforall_set As (esubst \<tau> E) \<triangleright> Var x : tsubst \<tau> A" and run: "infer As E (Var x) A V r"
  have vE: "valid_env E" and EV: "ftv_env E \<subseteq> fset V" and AV: "ftv A \<subseteq> fset V"
    using inv by (simp_all add: infer_inv_def)
  from run obtain h \<rho> where inj: "inj_on h (fset As)" and hV: "\<forall>\<alpha> \<in> fset As. Inl (h \<alpha>) |\<notin>| V"
    and \<rho>: "Inr \<rho> |\<notin>| V" "pvar \<rho> = {|x|}"
    and u: "unify (TEnv (esubst (qsubst (fset As) (\<lambda>\<alpha>. TVar (h \<alpha>))) E)) (TEnv (\<lbrace>x : A\<rbrace> Env fmempty \<rho>))
      (finsert (Inr \<rho>) (V |\<union>| (\<lambda>\<alpha>. Inl (h \<alpha>)) |`| As)) r"
    by (rule infer_VarE_gen)
  note UI = Var_unify_inv[OF inv hV \<rho>]
  let ?\<epsilon> = "sforall_set As (esubst \<tau> E)"
  obtain m \<rho>' where \<epsilon>m: "?\<epsilon> = SE m \<rho>'" by (cases ?\<epsilon>)
  have ty': "SE m \<rho>' \<triangleright> Var x : tsubst \<tau> A" using ty by (simp only: \<epsilon>m)
  then obtain \<sigma> f where mx: "fmlookup m x = Some \<sigma>" and \<tau>A: "tsubst \<tau> A = sinst f \<sigma>"
    and f: "\<forall>i. valid_ty (f i)"
    by (auto elim: sdtyping_SE_VarE)
  let ?g = "\<lambda>\<beta>. if \<beta> \<in> h ` fset As then f (inv_into (fset As) h \<beta>) else fst \<tau> \<beta>"
  let ?F = "env_drop x (sinst_env f ?\<epsilon>)"
  let ?\<tau>' = "(?g, (snd \<tau>)(\<rho> := ?F))"
  have v1: "valid_subst (?g, snd \<tau>)"
    by (rule valid_subst_fst[where S = "h ` fset As", OF v\<tau>]) (use f in simp_all)
  have v\<epsilon>: "valid_senv ?\<epsilon>" using v\<tau> vE by (simp add: valid_esubst)
  have vSE: "valid_senv (SE m \<rho>')" using v\<epsilon> by (simp only: \<epsilon>m)
  have vF0': "valid_env (sinst_env f (SE m \<rho>'))" using vSE f by (auto simp: valid_sinst)
  have vF0: "valid_env (sinst_env f ?\<epsilon>)" using vF0' by (simp only: \<epsilon>m)
  have lkx: "elookup (sinst_env f ?\<epsilon>) x = Some (tsubst \<tau> A)" using \<epsilon>m mx \<tau>A by simp
  have "x |\<in>| edom (sinst_env f ?\<epsilon>)"
  proof (rule ccontr)
    assume "x |\<notin>| edom (sinst_env f ?\<epsilon>)"
    then have "elookup (sinst_env f ?\<epsilon>) x = None" by (simp add: elookup_None_iff)
    with lkx show False by simp
  qed
  with vF0 have x\<epsilon>: "x |\<in>| pvar (erow (sinst_env f ?\<epsilon>))" by (rule edom_pvar)
  have vF: "valid_env ?F" using vF0 by (rule valid_env_drop)
  have F1: "edom ?F |\<inter>| pvar \<rho> = {||}" by (rule fset_eqI) (use \<rho>(2) in auto)
  have F2: "pvar \<rho> |\<subseteq>| pvar (erow ?F)" using \<rho>(2) x\<epsilon> by auto
  have v': "valid_subst ?\<tau>'" using valid_subst_snd_upd[OF v1 vF F1 F2] by simp
  have agree: "\<forall>v \<in> fset V. vimg ?\<tau>' v = vimg \<tau> v"
  proof
    fix v
    assume vV: "v \<in> fset V"
    show "vimg ?\<tau>' v = vimg \<tau> v"
    proof (cases v)
      case (Inl \<beta>)
      have "\<beta> \<notin> h ` fset As" using hV vV Inl by auto
      then show ?thesis using Inl by simp
    next
      case (Inr \<rho>\<^sub>0)
      have "\<rho>\<^sub>0 \<noteq> \<rho>" using \<rho>(1) vV Inr by auto
      then show ?thesis using Inr by simp
    qed
  qed
  have gh: "\<forall>\<alpha> \<in> fset As. fst ?\<tau>' (h \<alpha>) = f \<alpha>" using inj by simp
  have e1: "esubst ?\<tau>' (esubst (qsubst (fset As) (\<lambda>\<alpha>. TVar (h \<alpha>))) E) = sinst_env f ?\<epsilon>"
    by (rule rename_unifier_esubst[OF As\<tau> inj hV EV gh agree])
  have x\<rho>: "x |\<in>| pvar (erow (Env fmempty \<rho>))" using \<rho>(2) by simp
  have \<tau>'A: "tsubst ?\<tau>' A = tsubst \<tau> A"
    by (rule sagree_tsubst) (use agree AV in blast)
  have "esubst ?\<tau>' (\<lbrace>x : A\<rbrace> Env fmempty \<rho>) = \<lbrace>x : tsubst ?\<tau>' A\<rbrace> esubst ?\<tau>' (Env fmempty \<rho>)"
    using v' x\<rho> by (rule esubst_ext)
  also have "\<dots> = \<lbrace>x : tsubst \<tau> A\<rbrace> ?F" by (simp only: \<tau>'A esubst_var snd_conv fun_upd_same)
  also have "\<dots> = sinst_env f ?\<epsilon>" using lkx by (rule env_ext_drop)
  finally have e2: "esubst ?\<tau>' (\<lbrace>x : A\<rbrace> Env fmempty \<rho>) = sinst_env f ?\<epsilon>" .
  have unif: "ty_unifier ?\<tau>' (TEnv (esubst (qsubst (fset As) (\<lambda>\<alpha>. TVar (h \<alpha>))) E))
      (TEnv (\<lbrace>x : A\<rbrace> Env fmempty \<rho>))"
    unfolding ty_unifier_def tsubst_TEnv e1 e2 using v' by simp
  obtain \<theta> V' where rS: "r = Some (\<theta>, V')"
    and mg: "more_general_on \<theta> ?\<tau>' (fset (finsert (Inr \<rho>) (V |\<union>| (\<lambda>\<alpha>. Inl (h \<alpha>)) |`| As)))"
    using Theorem_5_on_used[OF UI(1-3) unif u] by blast
  then obtain \<mu> where v\<mu>: "valid_subst \<mu>"
    and eq: "\<forall>v \<in> fset (finsert (Inr \<rho>) (V |\<union>| (\<lambda>\<alpha>. Inl (h \<alpha>)) |`| As)). vimg ?\<tau>' v = tsubst \<mu> (vimg \<theta> v)"
    unfolding more_general_on_iff by blast
  have "\<forall>v \<in> (ftv_env E - Inl ` fset As) \<union> ftv A. vimg \<tau> v = tsubst \<mu> (vimg \<theta> v)"
  proof
    fix v
    assume "v \<in> (ftv_env E - Inl ` fset As) \<union> ftv A"
    then have vV: "v \<in> fset V" using EV AV by blast
    have v0: "v \<in> fset (finsert (Inr \<rho>) (V |\<union>| (\<lambda>\<alpha>. Inl (h \<alpha>)) |`| As))" using vV by simp
    have "vimg \<tau> v = vimg ?\<tau>' v" using agree vV by simp
    also have "\<dots> = tsubst \<mu> (vimg \<theta> v)" using eq v0 by blast
    finally show "vimg \<tau> v = tsubst \<mu> (vimg \<theta> v)" .
  qed
  with rS v\<mu> show "\<exists>\<theta> V' \<mu>. r = Some (\<theta>, V') \<and> valid_subst \<mu> \<and>
      (\<forall>v \<in> (ftv_env E - Inl ` fset As) \<union> ftv A. vimg \<tau> v = tsubst \<mu> (vimg \<theta> v))"
    by blast
qed

text \<open>The case \<open>id\<close> (Theorem 9, case (2)).\<close>

lemma complete_Id: "complete_for Id"
  unfolding complete_for_def
proof (intro allI impI)
  fix As E A V \<tau> r
  assume inv: "infer_inv As E A V" and v\<tau>: "valid_subst \<tau>" and As\<tau>: "\<forall>\<alpha> \<in> fset As. Inl \<alpha> \<notin> svar \<tau>"
    and ty: "sforall_set As (esubst \<tau> E) \<triangleright> Id : tsubst \<tau> A" and run: "infer As E Id A V r"
  have vE: "valid_env E" and EV: "ftv_env E \<subseteq> fset V" and AV: "ftv A \<subseteq> fset V"
    using inv by (simp_all add: infer_inv_def)
  from run obtain h where inj: "inj_on h (fset As)" and hV: "\<forall>\<alpha> \<in> fset As. Inl (h \<alpha>) |\<notin>| V"
    and u: "unify (TEnv (esubst (qsubst (fset As) (\<lambda>\<alpha>. TVar (h \<alpha>))) E)) A
      (V |\<union>| (\<lambda>\<alpha>. Inl (h \<alpha>)) |`| As) r"
    by (rule infer_IdE_gen)
  note UI = Id_unify_inv[OF inv hV]
  let ?\<epsilon> = "sforall_set As (esubst \<tau> E)"
  from ty obtain f where \<tau>A: "tsubst \<tau> A = TEnv (sinst_env f ?\<epsilon>)" and f: "\<forall>i. valid_ty (f i)"
    by (auto elim: sdtyping_IdE)
  let ?g = "\<lambda>\<beta>. if \<beta> \<in> h ` fset As then f (inv_into (fset As) h \<beta>) else fst \<tau> \<beta>"
  let ?\<tau>' = "(?g, snd \<tau>)"
  have v': "valid_subst ?\<tau>'"
    by (rule valid_subst_fst[where S = "h ` fset As", OF v\<tau>]) (use f in simp_all)
  have agree: "\<forall>v \<in> fset V. vimg ?\<tau>' v = vimg \<tau> v"
  proof
    fix v
    assume vV: "v \<in> fset V"
    show "vimg ?\<tau>' v = vimg \<tau> v"
    proof (cases v)
      case (Inl \<beta>)
      have "\<beta> \<notin> h ` fset As" using hV vV Inl by auto
      then show ?thesis using Inl by simp
    next
      case (Inr \<rho>\<^sub>0)
      then show ?thesis by simp
    qed
  qed
  have gh: "\<forall>\<alpha> \<in> fset As. fst ?\<tau>' (h \<alpha>) = f \<alpha>" using inj by simp
  have e1: "esubst ?\<tau>' (esubst (qsubst (fset As) (\<lambda>\<alpha>. TVar (h \<alpha>))) E) = sinst_env f ?\<epsilon>"
    by (rule rename_unifier_esubst[OF As\<tau> inj hV EV gh agree])
  have \<tau>'A: "tsubst ?\<tau>' A = tsubst \<tau> A"
    by (rule sagree_tsubst) (use agree AV in blast)
  have unif: "ty_unifier ?\<tau>' (TEnv (esubst (qsubst (fset As) (\<lambda>\<alpha>. TVar (h \<alpha>))) E)) A"
    unfolding ty_unifier_def tsubst_TEnv e1 \<tau>'A \<tau>A using v' by simp
  obtain \<theta> V' where rS: "r = Some (\<theta>, V')"
    and mg: "more_general_on \<theta> ?\<tau>' (fset (V |\<union>| (\<lambda>\<alpha>. Inl (h \<alpha>)) |`| As))"
    using Theorem_5_on_used[OF UI(1-3) unif u] by blast
  then obtain \<mu> where v\<mu>: "valid_subst \<mu>"
    and eq: "\<forall>v \<in> fset (V |\<union>| (\<lambda>\<alpha>. Inl (h \<alpha>)) |`| As). vimg ?\<tau>' v = tsubst \<mu> (vimg \<theta> v)"
    unfolding more_general_on_iff by blast
  have "\<forall>v \<in> (ftv_env E - Inl ` fset As) \<union> ftv A. vimg \<tau> v = tsubst \<mu> (vimg \<theta> v)"
  proof
    fix v
    assume "v \<in> (ftv_env E - Inl ` fset As) \<union> ftv A"
    then have vV: "v \<in> fset V" using EV AV by blast
    have v0: "v \<in> fset (V |\<union>| (\<lambda>\<alpha>. Inl (h \<alpha>)) |`| As)" using vV by simp
    have "vimg \<tau> v = vimg ?\<tau>' v" using agree vV by simp
    also have "\<dots> = tsubst \<mu> (vimg \<theta> v)" using eq v0 by blast
    finally show "vimg \<tau> v = tsubst \<mu> (vimg \<theta> v)" .
  qed
  with rS v\<mu> show "\<exists>\<theta> V' \<mu>. r = Some (\<theta>, V') \<and> valid_subst \<mu> \<and>
      (\<forall>v \<in> (ftv_env E - Inl ` fset As) \<union> ftv A. vimg \<tau> v = tsubst \<mu> (vimg \<theta> v))"
    by blast
qed

text \<open>Bounds for the variables of updated substitutions.\<close>

lemma svar_fst_upd:
  assumes "\<forall>\<beta>. g \<beta> \<noteq> fst \<theta> \<beta> \<longrightarrow> \<beta> \<in> S"
  shows "svar (g, snd \<theta>) \<subseteq> svar \<theta> \<union> Inl ` S \<union> (\<Union>\<beta> \<in> S. ftv (g \<beta>))"
proof
  fix w
  assume "w \<in> svar (g, snd \<theta>)"
  then obtain v where v: "v \<in> sdom (g, snd \<theta>)" and w: "w = v \<or> w \<in> ftv (vimg (g, snd \<theta>) v)"
    by (auto simp: svar_def)
  show "w \<in> svar \<theta> \<union> Inl ` S \<union> (\<Union>\<beta> \<in> S. ftv (g \<beta>))"
  proof (cases v)
    case (Inl \<beta>)
    show ?thesis
    proof (cases "\<beta> \<in> S")
      case True
      with w Inl show ?thesis by auto
    next
      case False
      with assms have g: "g \<beta> = fst \<theta> \<beta>" by blast
      with v Inl have "v \<in> sdom \<theta>" by (simp add: in_sdom_vimg)
      then have "v \<in> svar \<theta>" and "ftv (vimg \<theta> v) \<subseteq> svar \<theta>"
        using sdom_subset_svar ftv_vimg_subset_svar by blast+
      with w Inl g show ?thesis by auto
    qed
  next
    case (Inr \<rho>)
    with v have "v \<in> sdom \<theta>" by (simp add: in_sdom_vimg)
    then have "v \<in> svar \<theta>" and "ftv (vimg \<theta> v) \<subseteq> svar \<theta>"
      using sdom_subset_svar ftv_vimg_subset_svar by blast+
    with w Inr show ?thesis by auto
  qed
qed

lemma svar_snd_upd: "svar (fst \<theta>, (snd \<theta>)(\<rho> := F)) \<subseteq> svar \<theta> \<union> insert (Inr \<rho>) (ftv_env F)"
proof
  fix w
  assume "w \<in> svar (fst \<theta>, (snd \<theta>)(\<rho> := F))"
  then obtain v where v: "v \<in> sdom (fst \<theta>, (snd \<theta>)(\<rho> := F))"
    and w: "w = v \<or> w \<in> ftv (vimg (fst \<theta>, (snd \<theta>)(\<rho> := F)) v)"
    by (auto simp: svar_def)
  show "w \<in> svar \<theta> \<union> insert (Inr \<rho>) (ftv_env F)"
  proof (cases "v = Inr \<rho>")
    case True
    with w show ?thesis by auto
  next
    case False
    then have vi: "vimg (fst \<theta>, (snd \<theta>)(\<rho> := F)) v = vimg \<theta> v" by (cases v) auto
    with v False have "v \<in> sdom \<theta>" by (cases v) (auto simp: sdom_def)
    then have "v \<in> svar \<theta>" and "ftv (vimg \<theta> v) \<subseteq> svar \<theta>"
      using sdom_subset_svar ftv_vimg_subset_svar by blast+
    with w vi show ?thesis by auto
  qed
qed

lemma tsubst_TFun': "tsubst \<theta> (A \<rightarrow> B) = tsubst \<theta> A \<rightarrow> tsubst \<theta> B"
  by simp

text \<open>The case \<open>M N\<close> (not presented in the proof of the paper).  The argument type \<open>C\<close> of
  rule App may contain quantified variables; it is renamed first (note G39).\<close>

lemma complete_App:
  assumes IHM: "complete_for M" and IHN: "complete_for N"
  shows "complete_for (App M N)"
  unfolding complete_for_def
proof (intro allI impI)
  fix As E B V \<tau> r
  assume inv: "infer_inv As E B V" and v\<tau>: "valid_subst \<tau>" and As\<tau>: "\<forall>\<alpha> \<in> fset As. Inl \<alpha> \<notin> svar \<tau>"
    and ty: "sforall_set As (esubst \<tau> E) \<triangleright> App M N : tsubst \<tau> B" and run: "infer As E (App M N) B V r"
  have vE: "valid_env E" and AsV: "Inl ` fset As \<subseteq> fset V" and EV: "ftv_env E \<subseteq> fset V"
    and BV: "ftv B \<subseteq> fset V" and AsB: "\<forall>\<alpha> \<in> fset As. Inl \<alpha> \<notin> ftv B"
    using inv by (simp_all add: infer_inv_def)
  let ?\<epsilon> = "sforall_set As (esubst \<tau> E)"
  from ty obtain C where tM: "?\<epsilon> \<triangleright> M : C \<rightarrow> tsubst \<tau> B" and tN: "?\<epsilon> \<triangleright> N : C"
    by (auto elim: sdtyping_AppE)
  obtain \<psi> where v\<psi>: "valid_subst \<psi>"
    and \<psi>\<epsilon>: "\<forall>\<epsilon>. fset As \<inter> Ftv_env \<epsilon> = {} \<longrightarrow> ssubst_env \<psi> \<epsilon> = \<epsilon>"
    and \<psi>U: "\<forall>U. (\<forall>\<alpha> \<in> fset As. Inl \<alpha> \<notin> ftv U) \<longrightarrow> tsubst \<psi> U = U"
    and \<psi>C: "\<forall>C. \<forall>\<alpha> \<in> fset As. Inl \<alpha> \<notin> ftv (tsubst \<psi> C)"
    by (rule As_renaming)
  have F\<epsilon>: "fset As \<inter> Ftv_env ?\<epsilon> = {}" by (auto simp: Ftv_sforall_set)
  have \<tau>B: "\<forall>\<alpha> \<in> fset As. Inl \<alpha> \<notin> ftv (tsubst \<tau> B)"
    using ftv_tsubst_svar[of \<tau> B] As\<tau> AsB by blast
  have \<psi>\<epsilon>': "ssubst_env \<psi> ?\<epsilon> = ?\<epsilon>" using \<psi>\<epsilon> F\<epsilon> by blast
  have \<psi>B: "tsubst \<psi> (tsubst \<tau> B) = tsubst \<tau> B" using \<psi>U \<tau>B by blast
  let ?C' = "tsubst \<psi> C"
  have tM': "?\<epsilon> \<triangleright> M : ?C' \<rightarrow> tsubst \<tau> B"
    using Lemma_8[OF tM v\<psi>] by (simp only: \<psi>\<epsilon>' tsubst_TFun' \<psi>B)
  have tN': "?\<epsilon> \<triangleright> N : ?C'" using Lemma_8[OF tN v\<psi>] by (simp only: \<psi>\<epsilon>')
  have vC': "valid_ty ?C'" using sdtyping_valid[OF tN'] by simp
  from run obtain \<alpha> r1 where \<alpha>: "Inl \<alpha> |\<notin>| V" and r1: "infer As E M (TVar \<alpha> \<rightarrow> B) (finsert (Inl \<alpha>) V) r1"
    and "r1 = None \<longrightarrow> r = None" and cont: "\<forall>\<theta>\<^sub>1 V\<^sub>1. r1 = Some (\<theta>\<^sub>1, V\<^sub>1) \<longrightarrow> (\<exists>r2. infer As (esubst \<theta>\<^sub>1 E) N (fst \<theta>\<^sub>1 \<alpha>) V\<^sub>1 r2 \<and>
       r = map_option (\<lambda>(\<theta>\<^sub>2, V\<^sub>2). (\<theta>\<^sub>1 \<circ>\<^sub>s \<theta>\<^sub>2, V\<^sub>2)) r2)"
    by (rule infer_AppE_gen)
  note I = App_inv[OF inv \<alpha>]
  have \<alpha>As: "\<alpha> \<notin> fset As" using \<alpha> AsV by auto
  let ?\<tau>1 = "((fst \<tau>)(\<alpha> := ?C'), snd \<tau>)"
  have v1: "valid_subst ?\<tau>1"
    by (rule valid_subst_fst[where S = "{\<alpha>}", OF v\<tau>]) (use vC' in simp_all)
  have As1: "\<forall>\<beta> \<in> fset As. Inl \<beta> \<notin> svar ?\<tau>1"
  proof -
    have "svar ?\<tau>1 \<subseteq> svar \<tau> \<union> Inl ` {\<alpha>} \<union> (\<Union>\<beta> \<in> {\<alpha>}. ftv (((fst \<tau>)(\<alpha> := ?C')) \<beta>))"
      by (rule svar_fst_upd) simp
    moreover have "\<forall>\<beta> \<in> fset As. Inl \<beta> \<notin> ftv ?C'" using \<psi>C by blast
    ultimately show ?thesis using As\<tau> \<alpha>As by auto
  qed
  have ag1: "vimg ?\<tau>1 v = vimg \<tau> v" if "v \<noteq> Inl \<alpha>" for v using that by (cases v) auto
  have \<alpha>E: "Inl \<alpha> \<notin> ftv_env E" and \<alpha>B: "Inl \<alpha> \<notin> ftv B" using \<alpha> EV BV by auto
  have eE: "esubst ?\<tau>1 E = esubst \<tau> E"
  proof (rule sagree_esubst, intro ballI)
    fix w
    assume "w \<in> ftv_env E"
    then have "w \<noteq> Inl \<alpha>" using \<alpha>E by blast
    then show "vimg ?\<tau>1 w = vimg \<tau> w" by (rule ag1)
  qed
  have eB: "tsubst ?\<tau>1 B = tsubst \<tau> B"
  proof (rule sagree_tsubst, intro ballI)
    fix w
    assume "w \<in> ftv B"
    then have "w \<noteq> Inl \<alpha>" using \<alpha>B by blast
    then show "vimg ?\<tau>1 w = vimg \<tau> w" by (rule ag1)
  qed
  have ty1: "sforall_set As (esubst ?\<tau>1 E) \<triangleright> M : tsubst ?\<tau>1 (TVar \<alpha> \<rightarrow> B)"
    using tM' by (simp add: eE eB)
  obtain \<theta>\<^sub>1 V\<^sub>1 \<mu>\<^sub>1 where r1S: "r1 = Some (\<theta>\<^sub>1, V\<^sub>1)" and v\<mu>1: "valid_subst \<mu>\<^sub>1"
    and m1: "\<forall>v \<in> (ftv_env E - Inl ` fset As) \<union> ftv (TVar \<alpha> \<rightarrow> B). vimg ?\<tau>1 v = tsubst \<mu>\<^sub>1 (vimg \<theta>\<^sub>1 v)"
    by (rule complete_forD[OF IHM I(1) v1 As1 ty1 r1])
  let ?X1 = "(ftv_env E - Inl ` fset As) \<union> ftv (TVar \<alpha> \<rightarrow> B)"
  have res1: "infer_res As E (TVar \<alpha> \<rightarrow> B) (finsert (Inl \<alpha>) V) \<theta>\<^sub>1 V\<^sub>1"
    using r1[unfolded r1S] I(1) refl by (rule infer_res_Some)
  have v\<theta>1: "valid_subst \<theta>\<^sub>1" and VV1: "fset (finsert (Inl \<alpha>) V) \<subseteq> fset V\<^sub>1" and s1V: "svar \<theta>\<^sub>1 \<subseteq> fset V\<^sub>1"
    using res1 by (simp_all add: infer_res_def res_on_def)
  have As\<theta>1: "\<forall>\<beta> \<in> fset As. Inl \<beta> \<notin> svar \<theta>\<^sub>1" using res1 I(1) by (rule infer_res_As)
  have X1As: "\<forall>v \<in> ?X1. \<forall>\<beta> \<in> fset As. v \<noteq> Inl \<beta>" using AsB \<alpha>As by auto
  have A\<tau>1: "\<forall>v \<in> ?X1. \<forall>\<beta> \<in> fset As. Inl \<beta> \<notin> ftv (vimg ?\<tau>1 v)"
    using X1As As1 ftv_vimg_svar[of ?\<tau>1] by blast
  have A\<theta>1: "\<forall>v \<in> ?X1. \<forall>\<beta> \<in> fset As. Inl \<beta> \<notin> ftv (vimg \<theta>\<^sub>1 v)"
    using X1As As\<theta>1 ftv_vimg_svar[of \<theta>\<^sub>1] by blast
  obtain \<mu>\<^sub>1' where v\<mu>1': "valid_subst \<mu>\<^sub>1'" and m1': "\<forall>v \<in> ?X1. vimg ?\<tau>1 v = tsubst \<mu>\<^sub>1' (vimg \<theta>\<^sub>1 v)"
    and As\<mu>1': "\<forall>\<beta> \<in> fset As. Inl \<beta> \<notin> svar \<mu>\<^sub>1'"
    and id1: "\<forall>w. w \<notin> (\<Union>v \<in> ?X1. ftv (vimg \<theta>\<^sub>1 v)) \<longrightarrow> vimg \<mu>\<^sub>1' w = var_ty w"
    by (rule mg_restrict[OF m1 v\<mu>1 v\<theta>1 A\<tau>1 A\<theta>1])
  from cont r1S obtain r2 where r2: "infer As (esubst \<theta>\<^sub>1 E) N (fst \<theta>\<^sub>1 \<alpha>) V\<^sub>1 r2"
    and rr: "r = map_option (\<lambda>(\<theta>\<^sub>2, V\<^sub>2). (\<theta>\<^sub>1 \<circ>\<^sub>s \<theta>\<^sub>2, V\<^sub>2)) r2"
    by blast
  have inv2: "infer_inv As (esubst \<theta>\<^sub>1 E) (fst \<theta>\<^sub>1 \<alpha>) V\<^sub>1" using res1 by (rule I(2))
  have e2: "esubst \<mu>\<^sub>1' (esubst \<theta>\<^sub>1 E) = esubst \<tau> E"
  proof -
    have "esubst \<mu>\<^sub>1' (esubst \<theta>\<^sub>1 E) = esubst (\<theta>\<^sub>1 \<circ>\<^sub>s \<mu>\<^sub>1') E" by (simp add: esubst_scomp)
    also have "\<dots> = esubst ?\<tau>1 E"
    proof (rule sagree_esubst, intro ballI)
      fix v
      assume vE: "v \<in> ftv_env E"
      show "vimg (\<theta>\<^sub>1 \<circ>\<^sub>s \<mu>\<^sub>1') v = vimg ?\<tau>1 v"
      proof (cases "v \<in> Inl ` fset As")
        case False
        with vE have "v \<in> ?X1" by blast
        with m1' have "vimg ?\<tau>1 v = tsubst \<mu>\<^sub>1' (vimg \<theta>\<^sub>1 v)" by blast
        then show ?thesis by simp
      next
        case True
        then obtain \<beta> where \<beta>: "\<beta> \<in> fset As" and v\<beta>: "v = Inl \<beta>" by blast
        have "Inl \<beta> \<notin> sdom \<theta>\<^sub>1" using As\<theta>1 \<beta> sdom_subset_svar by blast
        then have t1: "vimg \<theta>\<^sub>1 v = TVar \<beta>" using v\<beta> by (simp add: in_sdom_vimg)
        have "Inl \<beta> \<notin> (\<Union>v \<in> ?X1. ftv (vimg \<theta>\<^sub>1 v))" using A\<theta>1 \<beta> by blast
        then have t2: "vimg \<mu>\<^sub>1' (Inl \<beta>) = TVar \<beta>" using id1 by (metis var_ty_simps(1))
        have "Inl \<beta> \<notin> sdom ?\<tau>1" using As1 \<beta> sdom_subset_svar by blast
        then have t3: "vimg ?\<tau>1 v = TVar \<beta>" using v\<beta> by (simp add: in_sdom_vimg)
        show ?thesis using t1 t2 t3 v\<beta> by simp
      qed
    qed
    also have "\<dots> = esubst \<tau> E" by (rule eE)
    finally show ?thesis .
  qed
  have t2: "tsubst \<mu>\<^sub>1' (fst \<theta>\<^sub>1 \<alpha>) = ?C'"
  proof -
    have "Inl \<alpha> \<in> ?X1" using \<alpha>As by simp
    with m1' have "vimg ?\<tau>1 (Inl \<alpha>) = tsubst \<mu>\<^sub>1' (vimg \<theta>\<^sub>1 (Inl \<alpha>))" by blast
    then show ?thesis by simp
  qed
  have ty2: "sforall_set As (esubst \<mu>\<^sub>1' (esubst \<theta>\<^sub>1 E)) \<triangleright> N : tsubst \<mu>\<^sub>1' (fst \<theta>\<^sub>1 \<alpha>)"
    using tN' by (simp only: e2 t2)
  obtain \<theta>\<^sub>2 V\<^sub>2 \<mu>\<^sub>2 where r2S: "r2 = Some (\<theta>\<^sub>2, V\<^sub>2)" and v\<mu>2: "valid_subst \<mu>\<^sub>2"
    and m2: "\<forall>w \<in> (ftv_env (esubst \<theta>\<^sub>1 E) - Inl ` fset As) \<union> ftv (fst \<theta>\<^sub>1 \<alpha>).
      vimg \<mu>\<^sub>1' w = tsubst \<mu>\<^sub>2 (vimg \<theta>\<^sub>2 w)"
    by (rule complete_forD[OF IHN inv2 v\<mu>1' As\<mu>1' ty2 r2])
  let ?X2 = "(ftv_env (esubst \<theta>\<^sub>1 E) - Inl ` fset As) \<union> ftv (fst \<theta>\<^sub>1 \<alpha>)"
  have res2: "infer_res As (esubst \<theta>\<^sub>1 E) (fst \<theta>\<^sub>1 \<alpha>) V\<^sub>1 \<theta>\<^sub>2 V\<^sub>2"
    using r2[unfolded r2S] inv2 refl by (rule infer_res_Some)
  have s2X: "svar \<theta>\<^sub>2 \<subseteq> ?X2 \<union> (fset V\<^sub>2 - fset V\<^sub>1)" using res2 by (simp add: infer_res_def res_on_def)
  let ?X = "(ftv_env E - Inl ` fset As) \<union> ftv B"
  have m1X: "\<forall>v \<in> ?X. vimg \<tau> v = tsubst \<mu>\<^sub>1' (vimg \<theta>\<^sub>1 v)"
  proof
    fix v
    assume vX: "v \<in> ?X"
    then have "v \<noteq> Inl \<alpha>" using \<alpha>E \<alpha>B by auto
    then have "vimg \<tau> v = vimg ?\<tau>1 v" using ag1 by simp
    also have "\<dots> = tsubst \<mu>\<^sub>1' (vimg \<theta>\<^sub>1 v)"
    proof -
      have "v \<in> ?X1" using vX by auto
      with m1' show ?thesis by blast
    qed
    finally show "vimg \<tau> v = tsubst \<mu>\<^sub>1' (vimg \<theta>\<^sub>1 v)" .
  qed
  have cover: "\<forall>v \<in> ?X. \<forall>w \<in> ftv (vimg \<theta>\<^sub>1 v). w \<in> ?X2 \<or> w \<notin> svar \<theta>\<^sub>2"
  proof (intro ballI)
    fix v w
    assume vX: "v \<in> ?X" and w: "w \<in> ftv (vimg \<theta>\<^sub>1 v)"
    have "v \<in> fset V" using vX EV BV by blast
    moreover have "ftv (vimg \<theta>\<^sub>1 v) \<subseteq> insert v (svar \<theta>\<^sub>1)" by (rule ftv_vimg_svar)
    ultimately have "w \<in> fset V\<^sub>1" using w VV1 s1V by auto
    then show "w \<in> ?X2 \<or> w \<notin> svar \<theta>\<^sub>2" using s2X by blast
  qed
  obtain \<mu> where v\<mu>: "valid_subst \<mu>" and m: "\<forall>v \<in> ?X. vimg \<tau> v = tsubst \<mu> (vimg (\<theta>\<^sub>1 \<circ>\<^sub>s \<theta>\<^sub>2) v)"
    by (rule mg_compose[OF m1X m2 cover v\<mu>1' v\<mu>2])
  have "r = Some (\<theta>\<^sub>1 \<circ>\<^sub>s \<theta>\<^sub>2, V\<^sub>2)" using rr r2S by simp
  with v\<mu> m show "\<exists>\<theta> V' \<mu>. r = Some (\<theta>, V') \<and> valid_subst \<mu> \<and>
      (\<forall>v \<in> (ftv_env E - Inl ` fset As) \<union> ftv B. vimg \<tau> v = tsubst \<mu> (vimg \<theta> v))"
    by blast
qed

lemma ext_esubst_drop: "\<lbrace>x : A\<rbrace> esubst \<theta> (env_drop x E) = \<lbrace>x : A\<rbrace> esubst \<theta> E"
  by (rule env_eqI) (auto simp: elookup_esubst)

lemma sforall_set_SE_edom: "sforall_set As G = SE m \<rho> \<Longrightarrow> fmdom m = edom G"
  by (cases G) (auto simp: sforall_set_def)

text \<open>The case \<open>\<lambda>x.M\<close>, for a context \<open>E\<^sub>0\<close> that binds \<open>x\<close> (not presented in the proof of the
  paper): the given typing gives the substitution of the recursive call, and the substitution of
  that call, extended to the other variables, is a unifier for the second step.\<close>

lemma Lam_complete_core:
  assumes IH: "complete_for M"
    and inv: "infer_inv As E\<^sub>0 C W" and x: "elookup E\<^sub>0 x = Some A\<^sub>0"
    and v\<tau>: "valid_subst \<tau>" and As\<tau>: "\<forall>\<delta> \<in> fset As. Inl \<delta> \<notin> svar \<tau>"
    and ty: "sforall_set As (esubst \<tau> E\<^sub>0) \<triangleright> Lam x M : tsubst \<tau> C"
    and \<alpha>: "Inl \<alpha> |\<notin>| W" and \<beta>: "Inl \<beta> |\<notin>| W" and \<alpha>\<beta>: "\<alpha> \<noteq> \<beta>"
    and r1: "infer As (\<lbrace>x : TVar \<alpha>\<rbrace> env_drop x E\<^sub>0) M (TVar \<beta>) (finsert (Inl \<alpha>) (finsert (Inl \<beta>) W)) r1"
  shows "\<exists>\<theta>\<^sub>1 V\<^sub>1. r1 = Some (\<theta>\<^sub>1, V\<^sub>1) \<and>
    (\<forall>r2. unify (tsubst \<theta>\<^sub>1 C) (tsubst \<theta>\<^sub>1 (TVar \<alpha> \<rightarrow> TVar \<beta>)) V\<^sub>1 r2 \<longrightarrow>
      (\<exists>\<theta>\<^sub>2 V\<^sub>2 \<mu>. r2 = Some (\<theta>\<^sub>2, V\<^sub>2) \<and> valid_subst \<mu> \<and>
         (\<forall>v \<in> (ftv_env E\<^sub>0 - Inl ` fset As) \<union> ftv C. vimg \<tau> v = tsubst \<mu> (vimg (\<theta>\<^sub>1 \<circ>\<^sub>s \<theta>\<^sub>2) v))))"
proof -
  have vE: "valid_env E\<^sub>0" and vC: "valid_ty C" and AsV: "Inl ` fset As \<subseteq> fset W"
    and EV: "ftv_env E\<^sub>0 \<subseteq> fset W" and CV: "ftv C \<subseteq> fset W" and AsC: "\<forall>\<delta> \<in> fset As. Inl \<delta> \<notin> ftv C"
    using inv by (simp_all add: infer_inv_def)
  note I = Lam_inv[OF inv x \<alpha> \<beta> \<alpha>\<beta>]
  have \<alpha>As: "\<alpha> \<notin> fset As" and \<beta>As: "\<beta> \<notin> fset As" using \<alpha> \<beta> AsV by auto
  have "x |\<in>| edom E\<^sub>0" using x by (cases E\<^sub>0) (auto intro: fmdomI)
  with vE have xp: "x |\<in>| pvar (erow E\<^sub>0)" by (rule edom_pvar)
  let ?\<epsilon> = "sforall_set As (esubst \<tau> E\<^sub>0)"
  from ty obtain c m \<rho>' A' B' where \<epsilon>m: "?\<epsilon> = SE (fmupd x c m) \<rho>'" and CAB: "tsubst \<tau> C = A' \<rightarrow> B'"
    and tyM: "SE (fmupd x (smono A') m) \<rho>' \<triangleright> M : B'"
    by (auto elim: sdtyping_LamE)
  have "valid_ty (tsubst \<tau> C)" using sdtyping_valid[OF ty] by simp
  then have vA': "valid_ty A'" and vB': "valid_ty B'" unfolding CAB by simp_all
  have fAB: "ftv A' \<union> ftv B' \<subseteq> ftv C \<union> svar \<tau>"
    using ftv_tsubst_svar[of \<tau> C] by (simp add: CAB)
  have AAs: "\<forall>\<delta> \<in> fset As. Inl \<delta> \<notin> ftv A'" and BAs: "\<forall>\<delta> \<in> fset As. Inl \<delta> \<notin> ftv B'"
    using fAB AsC As\<tau> by blast+
  let ?g = "(fst \<tau>)(\<alpha> := A', \<beta> := B')"
  let ?\<tau>1 = "(?g, snd \<tau>)"
  have v1: "valid_subst ?\<tau>1"
    by (rule valid_subst_fst[where S = "{\<alpha>, \<beta>}", OF v\<tau>]) (use vA' vB' \<alpha>\<beta> in auto)
  have As1: "\<forall>\<delta> \<in> fset As. Inl \<delta> \<notin> svar ?\<tau>1"
  proof -
    have "svar ?\<tau>1 \<subseteq> svar \<tau> \<union> Inl ` {\<alpha>, \<beta>} \<union> (\<Union>b \<in> {\<alpha>, \<beta>}. ftv (?g b))"
      by (rule svar_fst_upd) auto
    moreover have "(\<Union>b \<in> {\<alpha>, \<beta>}. ftv (?g b)) = ftv A' \<union> ftv B'" using \<alpha>\<beta> by auto
    ultimately show ?thesis using As\<tau> \<alpha>As \<beta>As AAs BAs by auto
  qed
  have ag1: "vimg ?\<tau>1 v = vimg \<tau> v" if "v \<noteq> Inl \<alpha>" and "v \<noteq> Inl \<beta>" for v
    using that by (cases v) auto
  have fr: "Inl \<alpha> \<notin> fset W" "Inl \<beta> \<notin> fset W" using \<alpha> \<beta> by auto
  have agW: "vimg ?\<tau>1 v = vimg \<tau> v" if "v \<in> fset W" for v
    by (rule ag1) (use that fr in auto)
  have eD: "esubst ?\<tau>1 (env_drop x E\<^sub>0) = esubst \<tau> (env_drop x E\<^sub>0)"
  proof (rule sagree_esubst, intro ballI)
    fix w
    assume "w \<in> ftv_env (env_drop x E\<^sub>0)"
    then have "w \<in> fset W" using ftv_env_drop[of x E\<^sub>0] EV by blast
    then show "vimg ?\<tau>1 w = vimg \<tau> w" by (rule agW)
  qed
  have eC: "tsubst ?\<tau>1 C = tsubst \<tau> C"
  proof (rule sagree_tsubst, intro ballI)
    fix w
    assume "w \<in> ftv C"
    then have "w \<in> fset W" using CV by blast
    then show "vimg ?\<tau>1 w = vimg \<tau> w" by (rule agW)
  qed
  have xp': "x |\<in>| pvar (erow (env_drop x E\<^sub>0))" using xp by simp
  have e1: "esubst ?\<tau>1 (\<lbrace>x : TVar \<alpha>\<rbrace> env_drop x E\<^sub>0) = \<lbrace>x : A'\<rbrace> esubst \<tau> E\<^sub>0"
  proof -
    have "esubst ?\<tau>1 (\<lbrace>x : TVar \<alpha>\<rbrace> env_drop x E\<^sub>0) = \<lbrace>x : tsubst ?\<tau>1 (TVar \<alpha>)\<rbrace> esubst ?\<tau>1 (env_drop x E\<^sub>0)"
      using v1 xp' by (rule esubst_ext)
    also have "\<dots> = \<lbrace>x : A'\<rbrace> esubst \<tau> (env_drop x E\<^sub>0)" using \<alpha>\<beta> by (simp only: eD) simp
    also have "\<dots> = \<lbrace>x : A'\<rbrace> esubst \<tau> E\<^sub>0" by (rule ext_esubst_drop)
    finally show ?thesis .
  qed
  have e2: "sforall_set As (esubst ?\<tau>1 (\<lbrace>x : TVar \<alpha>\<rbrace> env_drop x E\<^sub>0)) = SE (fmupd x (smono A') m) \<rho>'"
  proof -
    have "sforall_set As (\<lbrace>x : A'\<rbrace> esubst \<tau> E\<^sub>0) =
        SE (fmupd x (sclose_map (\<lambda>\<alpha>. if \<alpha> |\<in>| As then Some \<alpha> else None) (smono A')) (fmupd x c m)) \<rho>'"
      using \<epsilon>m by (rule sforall_set_ext)
    also have "\<dots> = SE (fmupd x (smono A') m) \<rho>'" by (simp only: sclose_As_idle[OF AAs] fmupd_idem)
    finally show ?thesis by (simp only: e1)
  qed
  have t\<beta>: "tsubst ?\<tau>1 (TVar \<beta>) = B'" by simp
  have tyM1: "sforall_set As (esubst ?\<tau>1 (\<lbrace>x : TVar \<alpha>\<rbrace> env_drop x E\<^sub>0)) \<triangleright> M : tsubst ?\<tau>1 (TVar \<beta>)"
    using tyM by (simp only: e2 t\<beta>)
  obtain \<theta>\<^sub>1 V\<^sub>1 \<mu>\<^sub>1 where r1S: "r1 = Some (\<theta>\<^sub>1, V\<^sub>1)" and v\<mu>1: "valid_subst \<mu>\<^sub>1"
    and m1: "\<forall>v \<in> (ftv_env (\<lbrace>x : TVar \<alpha>\<rbrace> env_drop x E\<^sub>0) - Inl ` fset As) \<union> ftv (TVar \<beta>).
      vimg ?\<tau>1 v = tsubst \<mu>\<^sub>1 (vimg \<theta>\<^sub>1 v)"
    by (rule complete_forD[OF IH I(1) v1 As1 tyM1 r1])
  let ?X1 = "(ftv_env (\<lbrace>x : TVar \<alpha>\<rbrace> env_drop x E\<^sub>0) - Inl ` fset As) \<union> ftv (TVar \<beta>)"
  let ?X0 = "(ftv_env E\<^sub>0 - Inl ` fset As) \<union> ftv C"
  let ?V = "finsert (Inl \<alpha>) (finsert (Inl \<beta>) W)"
  have res1: "infer_res As (\<lbrace>x : TVar \<alpha>\<rbrace> env_drop x E\<^sub>0) (TVar \<beta>) ?V \<theta>\<^sub>1 V\<^sub>1"
    using r1[unfolded r1S] I(1) refl by (rule infer_res_Some)
  have v\<theta>1: "valid_subst \<theta>\<^sub>1" and VV1: "fset ?V \<subseteq> fset V\<^sub>1" and s1V: "svar \<theta>\<^sub>1 \<subseteq> fset V\<^sub>1"
    and s1X: "svar \<theta>\<^sub>1 \<subseteq> ?X1 \<union> (fset V\<^sub>1 - fset ?V)"
    using res1 unfolding infer_res_def res_on_def by blast+
  have X0: "?X0 \<subseteq> fset W" using EV CV by blast
  have Z: "\<forall>v \<in> ?X0 - ?X1. v \<notin> svar \<theta>\<^sub>1"
  proof
    fix v
    assume v: "v \<in> ?X0 - ?X1"
    then have "v \<in> fset ?V" using X0 by auto
    with v s1X show "v \<notin> svar \<theta>\<^sub>1" by blast
  qed
  obtain \<mu>\<^sub>1' where v\<mu>1': "valid_subst \<mu>\<^sub>1'"
    and m1': "\<forall>v \<in> ?X1 \<union> (?X0 - ?X1). vimg ?\<tau>1 v = tsubst \<mu>\<^sub>1' (vimg \<theta>\<^sub>1 v)"
    by (rule mg_extend[OF m1 Z v\<mu>1 v1])
  have m0: "\<forall>v \<in> ?X0. vimg ?\<tau>1 v = tsubst \<mu>\<^sub>1' (vimg \<theta>\<^sub>1 v)" using m1' by blast
  have xd: "x |\<notin>| edom (env_drop x E\<^sub>0)" by simp
  have \<alpha>X1: "Inl \<alpha> \<in> ?X1" using \<alpha>As by (auto simp: ftv_env_ext[OF xd])
  have \<beta>X1: "Inl \<beta> \<in> ?X1" by simp
  have t1: "tsubst \<mu>\<^sub>1' (tsubst \<theta>\<^sub>1 C) = A' \<rightarrow> B'"
  proof -
    have "tsubst \<mu>\<^sub>1' (tsubst \<theta>\<^sub>1 C) = tsubst (\<theta>\<^sub>1 \<circ>\<^sub>s \<mu>\<^sub>1') C" by (simp add: tsubst_scomp)
    also have "\<dots> = tsubst ?\<tau>1 C"
    proof (rule sagree_tsubst, intro ballI)
      fix w
      assume "w \<in> ftv C"
      then have "w \<in> ?X0" by blast
      with m0 have "vimg ?\<tau>1 w = tsubst \<mu>\<^sub>1' (vimg \<theta>\<^sub>1 w)" by blast
      then show "vimg (\<theta>\<^sub>1 \<circ>\<^sub>s \<mu>\<^sub>1') w = vimg ?\<tau>1 w" by simp
    qed
    also have "\<dots> = A' \<rightarrow> B'" by (simp only: eC CAB)
    finally show ?thesis .
  qed
  have t2: "tsubst \<mu>\<^sub>1' (tsubst \<theta>\<^sub>1 (TVar \<alpha> \<rightarrow> TVar \<beta>)) = A' \<rightarrow> B'"
  proof -
    have "vimg ?\<tau>1 (Inl \<alpha>) = tsubst \<mu>\<^sub>1' (vimg \<theta>\<^sub>1 (Inl \<alpha>))" using m1' \<alpha>X1 by blast
    moreover have "vimg ?\<tau>1 (Inl \<beta>) = tsubst \<mu>\<^sub>1' (vimg \<theta>\<^sub>1 (Inl \<beta>))" using m1' \<beta>X1 by blast
    ultimately show ?thesis using \<alpha>\<beta> by simp
  qed
  have unif: "ty_unifier \<mu>\<^sub>1' (tsubst \<theta>\<^sub>1 C) (tsubst \<theta>\<^sub>1 (TVar \<alpha> \<rightarrow> TVar \<beta>))"
    unfolding ty_unifier_def using v\<mu>1' t1 t2 by simp
  have U: "valid_ty (tsubst \<theta>\<^sub>1 C)" "valid_ty (tsubst \<theta>\<^sub>1 (TVar \<alpha> \<rightarrow> TVar \<beta>))"
    "ftv (tsubst \<theta>\<^sub>1 C) \<union> ftv (tsubst \<theta>\<^sub>1 (TVar \<alpha> \<rightarrow> TVar \<beta>)) \<subseteq> fset V\<^sub>1"
    using I(2)[OF res1] by blast+
  have sub: "\<forall>v \<in> ?X0. ftv (vimg \<theta>\<^sub>1 v) \<subseteq> fset V\<^sub>1"
  proof
    fix v
    assume "v \<in> ?X0"
    then have "v \<in> fset V\<^sub>1" using X0 VV1 by auto
    moreover have "ftv (vimg \<theta>\<^sub>1 v) \<subseteq> insert v (svar \<theta>\<^sub>1)" by (rule ftv_vimg_svar)
    ultimately show "ftv (vimg \<theta>\<^sub>1 v) \<subseteq> fset V\<^sub>1" using s1V by blast
  qed
  have agX0: "vimg \<tau> v = vimg ?\<tau>1 v" if "v \<in> ?X0" for v
  proof -
    have "v \<in> fset W" using that X0 by blast
    then have "vimg ?\<tau>1 v = vimg \<tau> v" by (rule agW)
    then show ?thesis by simp
  qed
  have all2: "\<forall>r2. unify (tsubst \<theta>\<^sub>1 C) (tsubst \<theta>\<^sub>1 (TVar \<alpha> \<rightarrow> TVar \<beta>)) V\<^sub>1 r2 \<longrightarrow>
      (\<exists>\<theta>\<^sub>2 V\<^sub>2 \<mu>. r2 = Some (\<theta>\<^sub>2, V\<^sub>2) \<and> valid_subst \<mu> \<and>
         (\<forall>v \<in> ?X0. vimg \<tau> v = tsubst \<mu> (vimg (\<theta>\<^sub>1 \<circ>\<^sub>s \<theta>\<^sub>2) v)))"
  proof (intro allI impI)
    fix r2
    assume u: "unify (tsubst \<theta>\<^sub>1 C) (tsubst \<theta>\<^sub>1 (TVar \<alpha> \<rightarrow> TVar \<beta>)) V\<^sub>1 r2"
    obtain \<theta>\<^sub>2 V\<^sub>2 where r2S: "r2 = Some (\<theta>\<^sub>2, V\<^sub>2)" and mg: "more_general_on \<theta>\<^sub>2 \<mu>\<^sub>1' (fset V\<^sub>1)"
      using Theorem_5_on_used[OF U unif u] by blast
    then obtain \<mu> where v\<mu>: "valid_subst \<mu>" and m2: "\<forall>w \<in> fset V\<^sub>1. vimg \<mu>\<^sub>1' w = tsubst \<mu> (vimg \<theta>\<^sub>2 w)"
      unfolding more_general_on_iff by blast
    have m: "\<forall>v \<in> ?X0. vimg ?\<tau>1 v = tsubst \<mu> (vimg (\<theta>\<^sub>1 \<circ>\<^sub>s \<theta>\<^sub>2) v)"
      by (rule mg_compose_on[OF m0 m2 sub])
    have "\<forall>v \<in> ?X0. vimg \<tau> v = tsubst \<mu> (vimg (\<theta>\<^sub>1 \<circ>\<^sub>s \<theta>\<^sub>2) v)"
    proof
      fix v
      assume v: "v \<in> ?X0"
      then have "vimg \<tau> v = vimg ?\<tau>1 v" by (rule agX0)
      also have "\<dots> = tsubst \<mu> (vimg (\<theta>\<^sub>1 \<circ>\<^sub>s \<theta>\<^sub>2) v)" using m v by blast
      finally show "vimg \<tau> v = tsubst \<mu> (vimg (\<theta>\<^sub>1 \<circ>\<^sub>s \<theta>\<^sub>2) v)" .
    qed
    with r2S v\<mu> show "\<exists>\<theta>\<^sub>2 V\<^sub>2 \<mu>. r2 = Some (\<theta>\<^sub>2, V\<^sub>2) \<and> valid_subst \<mu> \<and>
        (\<forall>v \<in> ?X0. vimg \<tau> v = tsubst \<mu> (vimg (\<theta>\<^sub>1 \<circ>\<^sub>s \<theta>\<^sub>2) v))"
      by blast
  qed
  with r1S show ?thesis by blast
qed

text \<open>The case \<open>\<lambda>x.M\<close> (not presented in the proof of the paper).  When \<open>E\<close> has no \<open>x\<close>-binding,
  the typing puts the binding of \<open>x\<close> in \<open>\<rho>'\<tau>\<close>; so \<open>x \<notin> PVar(\<rho>')\<close>, and the substitution
  \<open>[\<rho>' := {x : \<gamma>}\<rho>]\<close> of Definition 25 is followed by \<open>\<tau>\<close> extended by \<open>\<gamma>\<close> and \<open>\<rho>\<close>.\<close>

lemma complete_Lam:
  assumes IH: "complete_for M"
  shows "complete_for (Lam x M)"
  unfolding complete_for_def
proof (intro allI impI)
  fix As E C V \<tau> r
  assume inv: "infer_inv As E C V" and v\<tau>: "valid_subst \<tau>" and As\<tau>: "\<forall>\<alpha> \<in> fset As. Inl \<alpha> \<notin> svar \<tau>"
    and ty: "sforall_set As (esubst \<tau> E) \<triangleright> Lam x M : tsubst \<tau> C" and run: "infer As E (Lam x M) C V r"
  have vE: "valid_env E" and vC: "valid_ty C" and AsV: "Inl ` fset As \<subseteq> fset V"
    and EV: "ftv_env E \<subseteq> fset V" and CV: "ftv C \<subseteq> fset V" and AsC: "\<forall>\<delta> \<in> fset As. Inl \<delta> \<notin> ftv C"
    using inv by (simp_all add: infer_inv_def)
  show "\<exists>\<theta> V' \<mu>. r = Some (\<theta>, V') \<and> valid_subst \<mu> \<and>
      (\<forall>v \<in> (ftv_env E - Inl ` fset As) \<union> ftv C. vimg \<tau> v = tsubst \<mu> (vimg \<theta> v))"
  proof (cases "elookup E x")
    case (Some A\<^sub>0)
    from run Some obtain \<alpha> \<beta> r1 where \<alpha>: "Inl \<alpha> |\<notin>| V" and \<beta>: "Inl \<beta> |\<notin>| V" and \<alpha>\<beta>: "\<alpha> \<noteq> \<beta>"
      and r1: "infer As (\<lbrace>x : TVar \<alpha>\<rbrace> env_drop x E) M (TVar \<beta>) (finsert (Inl \<alpha>) (finsert (Inl \<beta>) V)) r1"
      and "r1 = None \<longrightarrow> r = None"
      and cont: "\<forall>\<theta>\<^sub>1 V\<^sub>1. r1 = Some (\<theta>\<^sub>1, V\<^sub>1) \<longrightarrow> (\<exists>r2. unify (tsubst \<theta>\<^sub>1 C) (tsubst \<theta>\<^sub>1 (TVar \<alpha> \<rightarrow> TVar \<beta>)) V\<^sub>1 r2 \<and>
        r = map_option (\<lambda>(\<theta>\<^sub>2, V\<^sub>2). (\<theta>\<^sub>1 \<circ>\<^sub>s \<theta>\<^sub>2, V\<^sub>2)) r2)"
      by (rule infer_LamE_bound)
    obtain \<theta>\<^sub>1 V\<^sub>1 where r1S: "r1 = Some (\<theta>\<^sub>1, V\<^sub>1)"
      and all2: "\<forall>r2. unify (tsubst \<theta>\<^sub>1 C) (tsubst \<theta>\<^sub>1 (TVar \<alpha> \<rightarrow> TVar \<beta>)) V\<^sub>1 r2 \<longrightarrow>
        (\<exists>\<theta>\<^sub>2 V\<^sub>2 \<mu>. r2 = Some (\<theta>\<^sub>2, V\<^sub>2) \<and> valid_subst \<mu> \<and>
          (\<forall>v \<in> (ftv_env E - Inl ` fset As) \<union> ftv C. vimg \<tau> v = tsubst \<mu> (vimg (\<theta>\<^sub>1 \<circ>\<^sub>s \<theta>\<^sub>2) v)))"
      using Lam_complete_core[OF IH inv Some v\<tau> As\<tau> ty \<alpha> \<beta> \<alpha>\<beta> r1] by blast
    from cont r1S obtain r2 where u: "unify (tsubst \<theta>\<^sub>1 C) (tsubst \<theta>\<^sub>1 (TVar \<alpha> \<rightarrow> TVar \<beta>)) V\<^sub>1 r2"
      and rr: "r = map_option (\<lambda>(\<theta>\<^sub>2, V\<^sub>2). (\<theta>\<^sub>1 \<circ>\<^sub>s \<theta>\<^sub>2, V\<^sub>2)) r2"
      by blast
    from all2 u obtain \<theta>\<^sub>2 V\<^sub>2 \<mu> where r2S: "r2 = Some (\<theta>\<^sub>2, V\<^sub>2)" and v\<mu>: "valid_subst \<mu>"
      and m: "\<forall>v \<in> (ftv_env E - Inl ` fset As) \<union> ftv C. vimg \<tau> v = tsubst \<mu> (vimg (\<theta>\<^sub>1 \<circ>\<^sub>s \<theta>\<^sub>2) v)"
      by blast
    have "r = Some (\<theta>\<^sub>1 \<circ>\<^sub>s \<theta>\<^sub>2, V\<^sub>2)" using rr r2S by simp
    with v\<mu> m show ?thesis by blast
  next
    case None
    note xn = None
    let ?\<epsilon> = "sforall_set As (esubst \<tau> E)"
    from ty obtain c m \<rho>' where \<epsilon>m: "?\<epsilon> = SE (fmupd x c m) \<rho>'"
      by (auto elim: sdtyping_LamE)
    have xE': "x |\<in>| edom (esubst \<tau> E)" using sforall_set_SE_edom[OF \<epsilon>m, symmetric] by simp
    let ?F = "snd \<tau> (erow E)"
    have xF: "x |\<in>| edom ?F" using xn xE' by (auto simp: edom_esubst elookup_None_iff)
    have xp: "x |\<notin>| pvar (erow E)"
      using xF valid_substD(3)[OF v\<tau>, of "erow E"] by (auto simp: fset_eq_iff)
    from run xn xp obtain \<alpha> \<beta> \<gamma> \<rho> r1 where \<alpha>: "Inl \<alpha> |\<notin>| V" and \<beta>: "Inl \<beta> |\<notin>| V"
      and \<gamma>: "Inl \<gamma> |\<notin>| V" and \<alpha>\<beta>: "\<alpha> \<noteq> \<beta>" and \<alpha>\<gamma>: "\<alpha> \<noteq> \<gamma>" and \<beta>\<gamma>: "\<beta> \<noteq> \<gamma>"
      and \<rho>: "Inr \<rho> |\<notin>| V" and p\<rho>: "pvar \<rho> = finsert x (pvar (erow E))"
      and r1: "infer As (\<lbrace>x : TVar \<alpha>\<rbrace> env_drop x (esubst (esingle (erow E) (\<lbrace>x : TVar \<gamma>\<rbrace> Env fmempty \<rho>)) E)) M
        (TVar \<beta>) (finsert (Inl \<alpha>) (finsert (Inl \<beta>) (finsert (Inl \<gamma>) (finsert (Inr \<rho>) V)))) r1"
      and c1: "case r1 of None \<Rightarrow> r = None | Some (\<theta>\<^sub>1, V\<^sub>1) \<Rightarrow> (\<exists>r2.
         unify (tsubst \<theta>\<^sub>1 (tsubst (esingle (erow E) (\<lbrace>x : TVar \<gamma>\<rbrace> Env fmempty \<rho>)) C))
           (tsubst \<theta>\<^sub>1 (TVar \<alpha> \<rightarrow> TVar \<beta>)) V\<^sub>1 r2 \<and>
         r = map_option (\<lambda>(\<theta>\<^sub>2, V\<^sub>2). (esingle (erow E) (\<lbrace>x : TVar \<gamma>\<rbrace> Env fmempty \<rho>) \<circ>\<^sub>s \<theta>\<^sub>1 \<circ>\<^sub>s \<theta>\<^sub>2, V\<^sub>2)) r2)"
      by (rule infer_LamE_unbound)
    let ?\<sigma> = "esingle (erow E) (\<lbrace>x : TVar \<gamma>\<rbrace> Env fmempty \<rho>)"
    let ?W = "finsert (Inl \<gamma>) (finsert (Inr \<rho>) V)"
    note S = LamU_subst[OF inv xp \<gamma> \<rho> p\<rho>]
    have vF: "valid_env ?F" using v\<tau> by (rule valid_substD(2))
    have "elookup ?F x \<noteq> None" using xF by (simp add: elookup_None_iff)
    then obtain T where FT: "elookup ?F x = Some T" by blast
    have vT: "valid_ty T" using vF FT by (cases ?F) auto
    let ?g = "(fst \<tau>)(\<gamma> := T)"
    let ?F' = "env_drop x ?F"
    let ?\<tau>0 = "(?g, (snd \<tau>)(\<rho> := ?F'))"
    have v01: "valid_subst (?g, snd \<tau>)"
      by (rule valid_subst_fst[where S = "{\<gamma>}", OF v\<tau>]) (use vT in simp_all)
    have vF': "valid_env ?F'" using vF by (rule valid_env_drop)
    have F1: "edom ?F' |\<inter>| pvar \<rho> = {||}"
    proof -
      have "edom ?F |\<inter>| pvar (erow E) = {||}" using v\<tau> by (rule valid_substD(3))
      then show ?thesis using p\<rho> by (auto simp: fset_eq_iff)
    qed
    have F2: "pvar \<rho> |\<subseteq>| pvar (erow ?F')"
    proof -
      have "pvar (erow E) |\<subseteq>| pvar (erow ?F)" using v\<tau> by (rule valid_substD(4))
      moreover have "x |\<in>| pvar (erow ?F)" using vF xF by (rule edom_pvar)
      ultimately show ?thesis using p\<rho> by auto
    qed
    have v0: "valid_subst ?\<tau>0" using valid_subst_snd_upd[OF v01 vF' F1 F2] by simp
    have \<gamma>As: "\<gamma> \<notin> fset As" using \<gamma> AsV by auto
    have As0: "\<forall>\<delta> \<in> fset As. Inl \<delta> \<notin> svar ?\<tau>0"
    proof -
      have "svar (?g, snd \<tau>) \<subseteq> svar \<tau> \<union> Inl ` {\<gamma>} \<union> (\<Union>b \<in> {\<gamma>}. ftv (?g b))"
        by (rule svar_fst_upd) simp
      then have s1: "svar (?g, snd \<tau>) \<subseteq> insert (Inl \<gamma>) (svar \<tau> \<union> ftv T)" by auto
      have s2: "svar ?\<tau>0 \<subseteq> svar (?g, snd \<tau>) \<union> insert (Inr \<rho>) (ftv_env ?F')"
        using svar_snd_upd[of "(?g, snd \<tau>)" \<rho> ?F'] by simp
      have fT: "ftv T \<subseteq> ftv_env ?F" using FT by (rule ftv_elookup_subset)
      have fF: "ftv_env ?F \<subseteq> insert (Inr (erow E)) (svar \<tau>)" by (rule ftv_snd_svar)
      have fF': "ftv_env ?F' \<subseteq> ftv_env ?F" by (rule ftv_env_drop)
      have "svar ?\<tau>0 \<subseteq> insert (Inr \<rho>) (insert (Inl \<gamma>) (insert (Inr (erow E)) (svar \<tau>)))"
      proof
        fix w
        assume "w \<in> svar ?\<tau>0"
        with s2 have "w \<in> svar (?g, snd \<tau>) \<or> w = Inr \<rho> \<or> w \<in> ftv_env ?F'" by blast
        then show "w \<in> insert (Inr \<rho>) (insert (Inl \<gamma>) (insert (Inr (erow E)) (svar \<tau>)))"
        proof (elim disjE)
          assume "w \<in> svar (?g, snd \<tau>)"
          with s1 have "w = Inl \<gamma> \<or> w \<in> svar \<tau> \<or> w \<in> ftv T" by blast
          then show ?thesis using fT fF by blast
        next
          assume "w = Inr \<rho>"
          then show ?thesis by simp
        next
          assume "w \<in> ftv_env ?F'"
          then show ?thesis using fF' fF by blast
        qed
      qed
      then show ?thesis using As\<tau> \<gamma>As by blast
    qed
    have x\<rho>: "x |\<in>| pvar (erow (Env fmempty \<rho>))" using p\<rho> by simp
    have eF: "esubst ?\<tau>0 (\<lbrace>x : TVar \<gamma>\<rbrace> Env fmempty \<rho>) = ?F"
    proof -
      have "esubst ?\<tau>0 (\<lbrace>x : TVar \<gamma>\<rbrace> Env fmempty \<rho>) = \<lbrace>x : tsubst ?\<tau>0 (TVar \<gamma>)\<rbrace> esubst ?\<tau>0 (Env fmempty \<rho>)"
        using v0 x\<rho> by (rule esubst_ext)
      also have "\<dots> = \<lbrace>x : T\<rbrace> ?F'" by (simp only: tsubst_TVar' esubst_var fst_conv snd_conv fun_upd_same)
      also have "\<dots> = ?F" using FT by (rule env_ext_drop)
      finally show ?thesis .
    qed
    have eqV: "vimg \<tau> v = tsubst ?\<tau>0 (vimg ?\<sigma> v)" if vV: "v \<in> fset V" for v
    proof (cases "v = Inr (erow E)")
      case True
      have "tsubst ?\<tau>0 (vimg ?\<sigma> v) = tsubst ?\<tau>0 (TEnv (\<lbrace>x : TVar \<gamma>\<rbrace> Env fmempty \<rho>))"
        using True by (simp add: vimg_esingle)
      also have "\<dots> = TEnv (esubst ?\<tau>0 (\<lbrace>x : TVar \<gamma>\<rbrace> Env fmempty \<rho>))" by (rule tsubst_TEnv)
      also have "\<dots> = TEnv ?F" by (simp only: eF)
      also have "\<dots> = vimg \<tau> v" using True by simp
      finally show ?thesis by (rule sym)
    next
      case False
      have "vimg ?\<sigma> v = var_ty v" using False by (simp add: vimg_esingle)
      moreover have "vimg ?\<tau>0 v = vimg \<tau> v"
      proof (cases v)
        case (Inl b)
        have "b \<noteq> \<gamma>" using \<gamma> vV Inl by auto
        then show ?thesis using Inl by simp
      next
        case (Inr \<rho>\<^sub>1)
        have "\<rho>\<^sub>1 \<noteq> \<rho>" using \<rho> vV Inr by auto
        then show ?thesis using Inr by simp
      qed
      ultimately show ?thesis by simp
    qed
    have eE0: "esubst ?\<tau>0 (esubst ?\<sigma> E) = esubst \<tau> E"
    proof -
      have "esubst ?\<tau>0 (esubst ?\<sigma> E) = esubst (?\<sigma> \<circ>\<^sub>s ?\<tau>0) E" by (simp only: esubst_scomp)
      also have "\<dots> = esubst \<tau> E"
      proof (rule sagree_esubst, intro ballI)
        fix w
        assume "w \<in> ftv_env E"
        then have "w \<in> fset V" using EV by blast
        then have "vimg \<tau> w = tsubst ?\<tau>0 (vimg ?\<sigma> w)" by (rule eqV)
        then show "vimg (?\<sigma> \<circ>\<^sub>s ?\<tau>0) w = vimg \<tau> w" by (simp only: vimg_scomp)
      qed
      finally show ?thesis .
    qed
    have eC0: "tsubst ?\<tau>0 (tsubst ?\<sigma> C) = tsubst \<tau> C"
    proof -
      have "tsubst ?\<tau>0 (tsubst ?\<sigma> C) = tsubst (?\<sigma> \<circ>\<^sub>s ?\<tau>0) C" by (simp only: tsubst_scomp)
      also have "\<dots> = tsubst \<tau> C"
      proof (rule sagree_tsubst, intro ballI)
        fix w
        assume "w \<in> ftv C"
        then have "w \<in> fset V" using CV by blast
        then have "vimg \<tau> w = tsubst ?\<tau>0 (vimg ?\<sigma> w)" by (rule eqV)
        then show "vimg (?\<sigma> \<circ>\<^sub>s ?\<tau>0) w = vimg \<tau> w" by (simp only: vimg_scomp)
      qed
      finally show ?thesis .
    qed
    have ty0: "sforall_set As (esubst ?\<tau>0 (esubst ?\<sigma> E)) \<triangleright> Lam x M : tsubst ?\<tau>0 (tsubst ?\<sigma> C)"
      using ty by (simp only: eE0 eC0)
    have \<alpha>W: "Inl \<alpha> |\<notin>| ?W" and \<beta>W: "Inl \<beta> |\<notin>| ?W" using \<alpha> \<beta> \<alpha>\<gamma> \<beta>\<gamma> by auto
    obtain \<theta>\<^sub>1 V\<^sub>1 where r1S: "r1 = Some (\<theta>\<^sub>1, V\<^sub>1)"
      and all2: "\<forall>r2. unify (tsubst \<theta>\<^sub>1 (tsubst ?\<sigma> C)) (tsubst \<theta>\<^sub>1 (TVar \<alpha> \<rightarrow> TVar \<beta>)) V\<^sub>1 r2 \<longrightarrow>
        (\<exists>\<theta>\<^sub>2 V\<^sub>2 \<mu>. r2 = Some (\<theta>\<^sub>2, V\<^sub>2) \<and> valid_subst \<mu> \<and>
          (\<forall>v \<in> (ftv_env (esubst ?\<sigma> E) - Inl ` fset As) \<union> ftv (tsubst ?\<sigma> C).
             vimg ?\<tau>0 v = tsubst \<mu> (vimg (\<theta>\<^sub>1 \<circ>\<^sub>s \<theta>\<^sub>2) v)))"
      using Lam_complete_core[OF IH S(3) S(2) v0 As0 ty0 \<alpha>W \<beta>W \<alpha>\<beta> r1] by blast
    have c1': "\<exists>r2. unify (tsubst \<theta>\<^sub>1 (tsubst ?\<sigma> C)) (tsubst \<theta>\<^sub>1 (TVar \<alpha> \<rightarrow> TVar \<beta>)) V\<^sub>1 r2 \<and>
        r = map_option (\<lambda>(\<theta>\<^sub>2, V\<^sub>2). (?\<sigma> \<circ>\<^sub>s \<theta>\<^sub>1 \<circ>\<^sub>s \<theta>\<^sub>2, V\<^sub>2)) r2"
      using c1[unfolded r1S] by (simp only: option.case prod.case)
    then obtain r2 where u: "unify (tsubst \<theta>\<^sub>1 (tsubst ?\<sigma> C)) (tsubst \<theta>\<^sub>1 (TVar \<alpha> \<rightarrow> TVar \<beta>)) V\<^sub>1 r2"
      and rr: "r = map_option (\<lambda>(\<theta>\<^sub>2, V\<^sub>2). (?\<sigma> \<circ>\<^sub>s \<theta>\<^sub>1 \<circ>\<^sub>s \<theta>\<^sub>2, V\<^sub>2)) r2"
      by blast
    from all2 u obtain \<theta>\<^sub>2 V\<^sub>2 \<mu> where r2S: "r2 = Some (\<theta>\<^sub>2, V\<^sub>2)" and v\<mu>: "valid_subst \<mu>"
      and m0: "\<forall>v \<in> (ftv_env (esubst ?\<sigma> E) - Inl ` fset As) \<union> ftv (tsubst ?\<sigma> C).
        vimg ?\<tau>0 v = tsubst \<mu> (vimg (\<theta>\<^sub>1 \<circ>\<^sub>s \<theta>\<^sub>2) v)"
      by blast
    have sub: "\<forall>v \<in> (ftv_env E - Inl ` fset As) \<union> ftv C.
        ftv (vimg ?\<sigma> v) \<subseteq> (ftv_env (esubst ?\<sigma> E) - Inl ` fset As) \<union> ftv (tsubst ?\<sigma> C)"
    proof
      fix v
      assume v: "v \<in> (ftv_env E - Inl ` fset As) \<union> ftv C"
      have As': "\<forall>\<delta> \<in> fset As. Inl \<delta> \<notin> ftv (vimg ?\<sigma> v)"
      proof -
        have "ftv (vimg ?\<sigma> v) \<subseteq> insert v (svar ?\<sigma>)" by (rule ftv_vimg_svar)
        moreover have "\<forall>\<delta> \<in> fset As. v \<noteq> Inl \<delta>" using v AsC by auto
        ultimately show ?thesis using S(4) by blast
      qed
      from v show "ftv (vimg ?\<sigma> v) \<subseteq> (ftv_env (esubst ?\<sigma> E) - Inl ` fset As) \<union> ftv (tsubst ?\<sigma> C)"
      proof
        assume "v \<in> ftv_env E - Inl ` fset As"
        then have "v \<in> ftv_env E" by blast
        with S(1) vE have "ftv (vimg ?\<sigma> v) \<subseteq> ftv_env (esubst ?\<sigma> E)" by (rule ftv_vimg_esubst)
        with As' show ?thesis by blast
      next
        assume "v \<in> ftv C"
        with S(1) vC have "ftv (vimg ?\<sigma> v) \<subseteq> ftv (tsubst ?\<sigma> C)" by (rule ftv_vimg_tsubst)
        then show ?thesis by blast
      qed
    qed
    have eqX: "\<forall>v \<in> (ftv_env E - Inl ` fset As) \<union> ftv C. vimg \<tau> v = tsubst ?\<tau>0 (vimg ?\<sigma> v)"
    proof
      fix v
      assume "v \<in> (ftv_env E - Inl ` fset As) \<union> ftv C"
      then have "v \<in> fset V" using EV CV by blast
      then show "vimg \<tau> v = tsubst ?\<tau>0 (vimg ?\<sigma> v)" by (rule eqV)
    qed
    have m: "\<forall>v \<in> (ftv_env E - Inl ` fset As) \<union> ftv C. vimg \<tau> v = tsubst \<mu> (vimg (?\<sigma> \<circ>\<^sub>s (\<theta>\<^sub>1 \<circ>\<^sub>s \<theta>\<^sub>2)) v)"
      by (rule mg_precompose[OF m0 sub eqX])
    have \<theta>eq: "?\<sigma> \<circ>\<^sub>s \<theta>\<^sub>1 \<circ>\<^sub>s \<theta>\<^sub>2 = ?\<sigma> \<circ>\<^sub>s (\<theta>\<^sub>1 \<circ>\<^sub>s \<theta>\<^sub>2)" by (rule scomp_assoc)
    have "r = Some (?\<sigma> \<circ>\<^sub>s \<theta>\<^sub>1 \<circ>\<^sub>s \<theta>\<^sub>2, V\<^sub>2)" using rr r2S by simp
    then have "r = Some (?\<sigma> \<circ>\<^sub>s (\<theta>\<^sub>1 \<circ>\<^sub>s \<theta>\<^sub>2), V\<^sub>2)" by (simp only: \<theta>eq)
    with v\<mu> m show ?thesis by blast
  qed
qed

text \<open>The case \<open>(M/x)\<cdot>N\<close> (not presented in the proof of the paper).  The type of \<open>x\<close> in the type
  of \<open>N\<close> may contain quantified variables; it is renamed first (note G39).\<close>

lemma complete_Extn:
  assumes IHM: "complete_for M" and IHN: "complete_for N"
  shows "complete_for (Extn M x N)"
  unfolding complete_for_def
proof (intro allI impI)
  fix As E A V \<tau> r
  assume inv: "infer_inv As E A V" and v\<tau>: "valid_subst \<tau>" and As\<tau>: "\<forall>\<delta> \<in> fset As. Inl \<delta> \<notin> svar \<tau>"
    and ty: "sforall_set As (esubst \<tau> E) \<triangleright> Extn M x N : tsubst \<tau> A"
    and run: "infer As E (Extn M x N) A V r"
  have vE: "valid_env E" and vA: "valid_ty A" and AsV: "Inl ` fset As \<subseteq> fset V"
    and EV: "ftv_env E \<subseteq> fset V" and AV: "ftv A \<subseteq> fset V" and AsA: "\<forall>\<delta> \<in> fset As. Inl \<delta> \<notin> ftv A"
    using inv by (simp_all add: infer_inv_def)
  let ?\<epsilon> = "sforall_set As (esubst \<tau> E)"
  from ty obtain A' C H where \<tau>A: "tsubst \<tau> A = TEnv (\<lbrace>x : A'\<rbrace> H)" and tM: "?\<epsilon> \<triangleright> M : A'"
    and tN: "?\<epsilon> \<triangleright> N : TEnv (\<lbrace>x : C\<rbrace> H)" and xH: "x |\<notin>| edom H"
    by (auto elim: sdtyping_ExtnE)
  have "valid_ty (tsubst \<tau> A)" using v\<tau> vA by (rule valid_tsubst)
  then have vxH: "valid_env (\<lbrace>x : A'\<rbrace> H)" unfolding \<tau>A by simp
  then have xpH: "x |\<in>| pvar (erow H)" and vA': "valid_ty A'" and vH: "valid_env H"
    by (simp_all add: valid_env_ext[OF xH])
  have As\<tau>A: "\<forall>\<delta> \<in> fset As. Inl \<delta> \<notin> ftv (tsubst \<tau> A)"
    using ftv_tsubst_svar[of \<tau> A] As\<tau> AsA by blast
  have fxH: "ftv (tsubst \<tau> A) = ftv A' \<union> ftv_env H"
    unfolding \<tau>A by (simp add: ftv_env_ext[OF xH])
  have AsA': "\<forall>\<delta> \<in> fset As. Inl \<delta> \<notin> ftv A'" and AsH: "\<forall>\<delta> \<in> fset As. Inl \<delta> \<notin> ftv_env H"
    using As\<tau>A fxH by blast+
  obtain \<psi> where v\<psi>: "valid_subst \<psi>"
    and \<psi>\<epsilon>: "\<forall>\<epsilon>. fset As \<inter> Ftv_env \<epsilon> = {} \<longrightarrow> ssubst_env \<psi> \<epsilon> = \<epsilon>"
    and \<psi>U: "\<forall>U. (\<forall>\<alpha> \<in> fset As. Inl \<alpha> \<notin> ftv U) \<longrightarrow> tsubst \<psi> U = U"
    and \<psi>C: "\<forall>C. \<forall>\<alpha> \<in> fset As. Inl \<alpha> \<notin> ftv (tsubst \<psi> C)"
    by (rule As_renaming)
  have F\<epsilon>: "fset As \<inter> Ftv_env ?\<epsilon> = {}" by (auto simp: Ftv_sforall_set)
  have \<psi>\<epsilon>': "ssubst_env \<psi> ?\<epsilon> = ?\<epsilon>" using \<psi>\<epsilon> F\<epsilon> by blast
  have "\<forall>\<alpha> \<in> fset As. Inl \<alpha> \<notin> ftv (TEnv H)" using AsH by simp
  with \<psi>U have \<psi>H: "tsubst \<psi> (TEnv H) = TEnv H" by blast
  have e\<psi>H: "esubst \<psi> H = H" using \<psi>H by simp
  let ?C' = "tsubst \<psi> C"
  have e\<psi>: "esubst \<psi> (\<lbrace>x : C\<rbrace> H) = \<lbrace>x : ?C'\<rbrace> H" using esubst_ext[OF v\<psi> xpH, of C] e\<psi>H by simp
  have tN': "?\<epsilon> \<triangleright> N : TEnv (\<lbrace>x : ?C'\<rbrace> H)"
    using Lemma_8[OF tN v\<psi>] by (simp only: \<psi>\<epsilon>' tsubst_TEnv e\<psi>)
  have "valid_ty (TEnv (\<lbrace>x : ?C'\<rbrace> H))" using sdtyping_valid[OF tN'] by simp
  then have vC': "valid_ty ?C'" by (simp add: valid_env_ext[OF xH])
  have AsC': "\<forall>\<delta> \<in> fset As. Inl \<delta> \<notin> ftv ?C'" using \<psi>C by blast
  from run obtain \<alpha> \<gamma> \<rho> r1 where \<alpha>: "Inl \<alpha> |\<notin>| V" and \<gamma>: "Inl \<gamma> |\<notin>| V" and \<alpha>\<gamma>: "\<alpha> \<noteq> \<gamma>"
    and \<rho>: "Inr \<rho> |\<notin>| V" and px: "pvar \<rho> = {|x|}"
    and r1: "infer As E M (TVar \<alpha>) (finsert (Inl \<alpha>) (finsert (Inl \<gamma>) (finsert (Inr \<rho>) V))) r1"
    and c1: "case r1 of None \<Rightarrow> r = None | Some (\<theta>\<^sub>1, V\<^sub>1) \<Rightarrow> (\<exists>r2.
       infer As (esubst \<theta>\<^sub>1 E) N (TEnv (\<lbrace>x : TVar \<gamma>\<rbrace> Env fmempty \<rho>)) V\<^sub>1 r2 \<and>
       (case r2 of None \<Rightarrow> r = None | Some (\<theta>\<^sub>2, V\<^sub>2) \<Rightarrow> (\<exists>r3.
          unify (tsubst \<theta>\<^sub>2 (tsubst \<theta>\<^sub>1 A)) (TEnv (\<lbrace>x : tsubst \<theta>\<^sub>2 (fst \<theta>\<^sub>1 \<alpha>)\<rbrace> snd \<theta>\<^sub>2 \<rho>)) V\<^sub>2 r3 \<and>
          r = map_option (\<lambda>(\<theta>\<^sub>3, V\<^sub>3). (\<theta>\<^sub>1 \<circ>\<^sub>s \<theta>\<^sub>2 \<circ>\<^sub>s \<theta>\<^sub>3, V\<^sub>3)) r3)))"
    by (rule infer_ExtnE_gen)
  note I = Extn_inv[OF inv \<alpha> \<gamma> \<alpha>\<gamma> \<rho> px]
  have \<alpha>As: "\<alpha> \<notin> fset As" and \<gamma>As: "\<gamma> \<notin> fset As" using \<alpha> \<gamma> AsV by auto
  let ?V' = "finsert (Inl \<alpha>) (finsert (Inl \<gamma>) (finsert (Inr \<rho>) V))"
  let ?g = "(fst \<tau>)(\<alpha> := A', \<gamma> := ?C')"
  let ?\<tau>1 = "(?g, (snd \<tau>)(\<rho> := H))"
  have v11: "valid_subst (?g, snd \<tau>)"
    by (rule valid_subst_fst[where S = "{\<alpha>, \<gamma>}", OF v\<tau>]) (use vA' vC' \<alpha>\<gamma> in auto)
  have H1: "edom H |\<inter>| pvar \<rho> = {||}" using xH px by (auto simp: fset_eq_iff)
  have H2: "pvar \<rho> |\<subseteq>| pvar (erow H)" using xpH px by simp
  have v1: "valid_subst ?\<tau>1" using valid_subst_snd_upd[OF v11 vH H1 H2] by simp
  have As1: "\<forall>\<delta> \<in> fset As. Inl \<delta> \<notin> svar ?\<tau>1"
  proof -
    have "svar (?g, snd \<tau>) \<subseteq> svar \<tau> \<union> Inl ` {\<alpha>, \<gamma>} \<union> (\<Union>b \<in> {\<alpha>, \<gamma>}. ftv (?g b))"
      by (rule svar_fst_upd) auto
    then have s1: "svar (?g, snd \<tau>) \<subseteq> insert (Inl \<alpha>) (insert (Inl \<gamma>) (svar \<tau> \<union> ftv A' \<union> ftv ?C'))"
      using \<alpha>\<gamma> by auto
    have s2: "svar ?\<tau>1 \<subseteq> svar (?g, snd \<tau>) \<union> insert (Inr \<rho>) (ftv_env H)"
      using svar_snd_upd[of "(?g, snd \<tau>)" \<rho> H] by simp
    have "svar ?\<tau>1 \<subseteq> insert (Inr \<rho>) (insert (Inl \<alpha>) (insert (Inl \<gamma>) (svar \<tau> \<union> ftv A' \<union> ftv ?C' \<union> ftv_env H)))"
      using s1 s2 by blast
    then show ?thesis using As\<tau> \<alpha>As \<gamma>As AsA' AsC' AsH by blast
  qed
  have ag1: "vimg ?\<tau>1 v = vimg \<tau> v" if "v \<in> fset V" for v
  proof (cases v)
    case (Inl b)
    have "b \<noteq> \<alpha>" "b \<noteq> \<gamma>" using \<alpha> \<gamma> that Inl by auto
    then show ?thesis using Inl by simp
  next
    case (Inr \<rho>\<^sub>1)
    have "\<rho>\<^sub>1 \<noteq> \<rho>" using \<rho> that Inr by auto
    then show ?thesis using Inr by simp
  qed
  have eE: "esubst ?\<tau>1 E = esubst \<tau> E"
  proof (rule sagree_esubst, intro ballI)
    fix w
    assume "w \<in> ftv_env E"
    then have "w \<in> fset V" using EV by blast
    then show "vimg ?\<tau>1 w = vimg \<tau> w" by (rule ag1)
  qed
  have eA: "tsubst ?\<tau>1 A = tsubst \<tau> A"
  proof (rule sagree_tsubst, intro ballI)
    fix w
    assume "w \<in> ftv A"
    then have "w \<in> fset V" using AV by blast
    then show "vimg ?\<tau>1 w = vimg \<tau> w" by (rule ag1)
  qed
  have ty1: "sforall_set As (esubst ?\<tau>1 E) \<triangleright> M : tsubst ?\<tau>1 (TVar \<alpha>)"
  proof -
    have "tsubst ?\<tau>1 (TVar \<alpha>) = A'" using \<alpha>\<gamma> by simp
    then show ?thesis using tM by (simp only: eE)
  qed
  obtain \<theta>\<^sub>1 V\<^sub>1 \<mu>\<^sub>1 where r1S: "r1 = Some (\<theta>\<^sub>1, V\<^sub>1)" and v\<mu>1: "valid_subst \<mu>\<^sub>1"
    and m1: "\<forall>v \<in> (ftv_env E - Inl ` fset As) \<union> ftv (TVar \<alpha>). vimg ?\<tau>1 v = tsubst \<mu>\<^sub>1 (vimg \<theta>\<^sub>1 v)"
    by (rule complete_forD[OF IHM I(1) v1 As1 ty1 r1])
  let ?X1 = "(ftv_env E - Inl ` fset As) \<union> ftv (TVar \<alpha>)"
  let ?X = "(ftv_env E - Inl ` fset As) \<union> ftv A"
  let ?Z = "(ftv A \<union> {Inl \<gamma>, Inr \<rho>}) - ?X1"
  have res1: "infer_res As E (TVar \<alpha>) ?V' \<theta>\<^sub>1 V\<^sub>1" using r1[unfolded r1S] I(1) refl by (rule infer_res_Some)
  have v\<theta>1: "valid_subst \<theta>\<^sub>1" and VV1: "fset ?V' \<subseteq> fset V\<^sub>1" and s1V: "svar \<theta>\<^sub>1 \<subseteq> fset V\<^sub>1"
    and s1X: "svar \<theta>\<^sub>1 \<subseteq> ?X1 \<union> (fset V\<^sub>1 - fset ?V')"
    using res1 unfolding infer_res_def res_on_def by blast+
  have As\<theta>1: "\<forall>\<delta> \<in> fset As. Inl \<delta> \<notin> svar \<theta>\<^sub>1" using res1 I(1) by (rule infer_res_As)
  have AV': "ftv A \<union> {Inl \<gamma>, Inr \<rho>} \<subseteq> fset ?V'" using AV by auto
  have Z: "\<forall>v \<in> ?Z. v \<notin> svar \<theta>\<^sub>1"
  proof
    fix v
    assume v: "v \<in> ?Z"
    then have "v \<in> fset ?V'" using AV' by blast
    with v s1X show "v \<notin> svar \<theta>\<^sub>1" by blast
  qed
  obtain \<mu>\<^sub>1' where v\<mu>1': "valid_subst \<mu>\<^sub>1'" and m1': "\<forall>v \<in> ?X1 \<union> ?Z. vimg ?\<tau>1 v = tsubst \<mu>\<^sub>1' (vimg \<theta>\<^sub>1 v)"
    by (rule mg_extend[OF m1 Z v\<mu>1 v1])
  have XZAs: "\<forall>v \<in> ?X1 \<union> ?Z. \<forall>\<delta> \<in> fset As. v \<noteq> Inl \<delta>" using AsA \<alpha>As \<gamma>As by auto
  have A\<tau>1: "\<forall>v \<in> ?X1 \<union> ?Z. \<forall>\<delta> \<in> fset As. Inl \<delta> \<notin> ftv (vimg ?\<tau>1 v)"
    using XZAs As1 ftv_vimg_svar[of ?\<tau>1] by blast
  have A\<theta>1: "\<forall>v \<in> ?X1 \<union> ?Z. \<forall>\<delta> \<in> fset As. Inl \<delta> \<notin> ftv (vimg \<theta>\<^sub>1 v)"
    using XZAs As\<theta>1 ftv_vimg_svar[of \<theta>\<^sub>1] by blast
  obtain \<mu>\<^sub>1'' where v\<mu>1'': "valid_subst \<mu>\<^sub>1''"
    and m1'': "\<forall>v \<in> ?X1 \<union> ?Z. vimg ?\<tau>1 v = tsubst \<mu>\<^sub>1'' (vimg \<theta>\<^sub>1 v)"
    and As\<mu>1'': "\<forall>\<delta> \<in> fset As. Inl \<delta> \<notin> svar \<mu>\<^sub>1''"
    and "\<forall>w. w \<notin> (\<Union>v \<in> ?X1 \<union> ?Z. ftv (vimg \<theta>\<^sub>1 v)) \<longrightarrow> vimg \<mu>\<^sub>1'' w = var_ty w"
    by (rule mg_restrict[OF m1' v\<mu>1' v\<theta>1 A\<tau>1 A\<theta>1])
  have c1': "\<exists>r2. infer As (esubst \<theta>\<^sub>1 E) N (TEnv (\<lbrace>x : TVar \<gamma>\<rbrace> Env fmempty \<rho>)) V\<^sub>1 r2 \<and>
      (case r2 of None \<Rightarrow> r = None | Some (\<theta>\<^sub>2, V\<^sub>2) \<Rightarrow> (\<exists>r3.
         unify (tsubst \<theta>\<^sub>2 (tsubst \<theta>\<^sub>1 A)) (TEnv (\<lbrace>x : tsubst \<theta>\<^sub>2 (fst \<theta>\<^sub>1 \<alpha>)\<rbrace> snd \<theta>\<^sub>2 \<rho>)) V\<^sub>2 r3 \<and>
         r = map_option (\<lambda>(\<theta>\<^sub>3, V\<^sub>3). (\<theta>\<^sub>1 \<circ>\<^sub>s \<theta>\<^sub>2 \<circ>\<^sub>s \<theta>\<^sub>3, V\<^sub>3)) r3))"
    using c1[unfolded r1S] by (simp only: option.case prod.case)
  then obtain r2 where r2: "infer As (esubst \<theta>\<^sub>1 E) N (TEnv (\<lbrace>x : TVar \<gamma>\<rbrace> Env fmempty \<rho>)) V\<^sub>1 r2"
    and c2: "case r2 of None \<Rightarrow> r = None | Some (\<theta>\<^sub>2, V\<^sub>2) \<Rightarrow> (\<exists>r3.
         unify (tsubst \<theta>\<^sub>2 (tsubst \<theta>\<^sub>1 A)) (TEnv (\<lbrace>x : tsubst \<theta>\<^sub>2 (fst \<theta>\<^sub>1 \<alpha>)\<rbrace> snd \<theta>\<^sub>2 \<rho>)) V\<^sub>2 r3 \<and>
         r = map_option (\<lambda>(\<theta>\<^sub>3, V\<^sub>3). (\<theta>\<^sub>1 \<circ>\<^sub>s \<theta>\<^sub>2 \<circ>\<^sub>s \<theta>\<^sub>3, V\<^sub>3)) r3)"
    by blast
  have inv2: "infer_inv As (esubst \<theta>\<^sub>1 E) (TEnv (\<lbrace>x : TVar \<gamma>\<rbrace> Env fmempty \<rho>)) V\<^sub>1" using res1 by (rule I(2))
  have \<gamma>X: "Inl \<gamma> \<in> ?X1 \<union> ?Z" and \<rho>X: "Inr \<rho> \<in> ?X1 \<union> ?Z" by auto
  have \<gamma>\<theta>1: "Inl \<gamma> \<notin> svar \<theta>\<^sub>1"
  proof -
    have "Inl \<gamma> \<notin> ?X1" using \<gamma> EV \<alpha>\<gamma> by auto
    moreover have "Inl \<gamma> \<in> fset ?V'" by simp
    ultimately show ?thesis using s1X by blast
  qed
  have \<rho>\<theta>1: "Inr \<rho> \<notin> svar \<theta>\<^sub>1"
  proof -
    have "Inr \<rho> \<notin> ?X1" using \<rho> EV by auto
    moreover have "Inr \<rho> \<in> fset ?V'" by simp
    ultimately show ?thesis using s1X by blast
  qed
  have \<theta>1\<gamma>: "fst \<theta>\<^sub>1 \<gamma> = TVar \<gamma>"
  proof -
    have "Inl \<gamma> \<notin> sdom \<theta>\<^sub>1" using \<gamma>\<theta>1 sdom_subset_svar by blast
    then show ?thesis by (simp add: in_sdom_vimg)
  qed
  have \<theta>1\<rho>: "snd \<theta>\<^sub>1 \<rho> = Env fmempty \<rho>"
  proof -
    have "Inr \<rho> \<notin> sdom \<theta>\<^sub>1" using \<rho>\<theta>1 sdom_subset_svar by blast
    then show ?thesis by (simp add: in_sdom_vimg)
  qed
  have \<mu>\<gamma>: "fst \<mu>\<^sub>1'' \<gamma> = ?C'"
  proof -
    have "vimg ?\<tau>1 (Inl \<gamma>) = tsubst \<mu>\<^sub>1'' (vimg \<theta>\<^sub>1 (Inl \<gamma>))" using m1'' \<gamma>X by blast
    then show ?thesis using \<theta>1\<gamma> by simp
  qed
  have \<mu>\<rho>: "snd \<mu>\<^sub>1'' \<rho> = H"
  proof -
    have "vimg ?\<tau>1 (Inr \<rho>) = tsubst \<mu>\<^sub>1'' (vimg \<theta>\<^sub>1 (Inr \<rho>))" using m1'' \<rho>X by blast
    then show ?thesis using \<theta>1\<rho> by simp
  qed
  have e2: "esubst \<mu>\<^sub>1'' (esubst \<theta>\<^sub>1 E) = esubst \<tau> E"
  proof -
    have "esubst \<mu>\<^sub>1'' (esubst \<theta>\<^sub>1 E) = esubst (\<theta>\<^sub>1 \<circ>\<^sub>s \<mu>\<^sub>1'') E" by (simp add: esubst_scomp)
    also have "\<dots> = esubst ?\<tau>1 E"
    proof (rule sagree_esubst, intro ballI)
      fix v
      assume vE: "v \<in> ftv_env E"
      show "vimg (\<theta>\<^sub>1 \<circ>\<^sub>s \<mu>\<^sub>1'') v = vimg ?\<tau>1 v"
      proof (cases "v \<in> Inl ` fset As")
        case False
        with vE have "v \<in> ?X1 \<union> ?Z" by blast
        with m1'' have "vimg ?\<tau>1 v = tsubst \<mu>\<^sub>1'' (vimg \<theta>\<^sub>1 v)" by blast
        then show ?thesis by simp
      next
        case True
        then obtain b where b: "b \<in> fset As" and vb: "v = Inl b" by blast
        have b\<alpha>\<gamma>: "b \<noteq> \<alpha>" "b \<noteq> \<gamma>" using b \<alpha>As \<gamma>As by auto
        have "Inl b \<notin> sdom \<theta>\<^sub>1" using As\<theta>1 b sdom_subset_svar by blast
        then have t1: "vimg \<theta>\<^sub>1 v = TVar b" using vb by (simp add: in_sdom_vimg)
        have "Inl b \<notin> sdom \<mu>\<^sub>1''" using As\<mu>1'' b sdom_subset_svar by blast
        then have t2: "fst \<mu>\<^sub>1'' b = TVar b" by (simp add: in_sdom_vimg)
        have "Inl b \<notin> sdom \<tau>" using As\<tau> b sdom_subset_svar by blast
        then have "fst \<tau> b = TVar b" by (simp add: in_sdom_vimg)
        then have t3: "vimg ?\<tau>1 v = TVar b" using vb b\<alpha>\<gamma> by simp
        show ?thesis using t1 t2 t3 by simp
      qed
    qed
    also have "\<dots> = esubst \<tau> E" by (rule eE)
    finally show ?thesis .
  qed
  have e3: "tsubst \<mu>\<^sub>1'' (TEnv (\<lbrace>x : TVar \<gamma>\<rbrace> Env fmempty \<rho>)) = TEnv (\<lbrace>x : ?C'\<rbrace> H)"
  proof -
    have x\<rho>: "x |\<in>| pvar (erow (Env fmempty \<rho>))" using px by simp
    have "esubst \<mu>\<^sub>1'' (\<lbrace>x : TVar \<gamma>\<rbrace> Env fmempty \<rho>) = \<lbrace>x : tsubst \<mu>\<^sub>1'' (TVar \<gamma>)\<rbrace> esubst \<mu>\<^sub>1'' (Env fmempty \<rho>)"
      using v\<mu>1'' x\<rho> by (rule esubst_ext)
    also have "\<dots> = \<lbrace>x : ?C'\<rbrace> H" by (simp only: tsubst_TVar' esubst_var \<mu>\<gamma> \<mu>\<rho>)
    finally show ?thesis by (simp only: tsubst_TEnv)
  qed
  have ty2: "sforall_set As (esubst \<mu>\<^sub>1'' (esubst \<theta>\<^sub>1 E)) \<triangleright> N : tsubst \<mu>\<^sub>1'' (TEnv (\<lbrace>x : TVar \<gamma>\<rbrace> Env fmempty \<rho>))"
    using tN' by (simp only: e2 e3)
  obtain \<theta>\<^sub>2 V\<^sub>2 \<mu>\<^sub>2 where r2S: "r2 = Some (\<theta>\<^sub>2, V\<^sub>2)" and v\<mu>2: "valid_subst \<mu>\<^sub>2"
    and m2: "\<forall>w \<in> (ftv_env (esubst \<theta>\<^sub>1 E) - Inl ` fset As) \<union> ftv (TEnv (\<lbrace>x : TVar \<gamma>\<rbrace> Env fmempty \<rho>)).
      vimg \<mu>\<^sub>1'' w = tsubst \<mu>\<^sub>2 (vimg \<theta>\<^sub>2 w)"
    by (rule complete_forD[OF IHN inv2 v\<mu>1'' As\<mu>1'' ty2 r2])
  let ?X2 = "(ftv_env (esubst \<theta>\<^sub>1 E) - Inl ` fset As) \<union> ftv (TEnv (\<lbrace>x : TVar \<gamma>\<rbrace> Env fmempty \<rho>))"
  have res2: "infer_res As (esubst \<theta>\<^sub>1 E) (TEnv (\<lbrace>x : TVar \<gamma>\<rbrace> Env fmempty \<rho>)) V\<^sub>1 \<theta>\<^sub>2 V\<^sub>2"
    using r2[unfolded r2S] inv2 refl by (rule infer_res_Some)
  have v\<theta>2: "valid_subst \<theta>\<^sub>2" and VV2: "fset V\<^sub>1 \<subseteq> fset V\<^sub>2" and s2V: "svar \<theta>\<^sub>2 \<subseteq> fset V\<^sub>2"
    and s2X: "svar \<theta>\<^sub>2 \<subseteq> ?X2 \<union> (fset V\<^sub>2 - fset V\<^sub>1)"
    using res2 unfolding infer_res_def res_on_def by blast+
  have cover: "\<forall>v \<in> ?X1 \<union> ?Z. \<forall>w \<in> ftv (vimg \<theta>\<^sub>1 v). w \<in> ?X2 \<or> w \<notin> svar \<theta>\<^sub>2"
  proof (intro ballI)
    fix v w
    assume v: "v \<in> ?X1 \<union> ?Z" and w: "w \<in> ftv (vimg \<theta>\<^sub>1 v)"
    have "v \<in> fset ?V'" using v EV AV' by auto
    moreover have "ftv (vimg \<theta>\<^sub>1 v) \<subseteq> insert v (svar \<theta>\<^sub>1)" by (rule ftv_vimg_svar)
    ultimately have "w \<in> fset V\<^sub>1" using w VV1 s1V by blast
    then show "w \<in> ?X2 \<or> w \<notin> svar \<theta>\<^sub>2" using s2X by blast
  qed
  obtain \<nu> where v\<nu>: "valid_subst \<nu>" and m12: "\<forall>v \<in> ?X1 \<union> ?Z. vimg ?\<tau>1 v = tsubst \<nu> (vimg (\<theta>\<^sub>1 \<circ>\<^sub>s \<theta>\<^sub>2) v)"
    by (rule mg_compose[OF m1'' m2 cover v\<mu>1'' v\<mu>2])
  have c2': "\<exists>r3. unify (tsubst \<theta>\<^sub>2 (tsubst \<theta>\<^sub>1 A)) (TEnv (\<lbrace>x : tsubst \<theta>\<^sub>2 (fst \<theta>\<^sub>1 \<alpha>)\<rbrace> snd \<theta>\<^sub>2 \<rho>)) V\<^sub>2 r3 \<and>
      r = map_option (\<lambda>(\<theta>\<^sub>3, V\<^sub>3). (\<theta>\<^sub>1 \<circ>\<^sub>s \<theta>\<^sub>2 \<circ>\<^sub>s \<theta>\<^sub>3, V\<^sub>3)) r3"
    using c2[unfolded r2S] by (simp only: option.case prod.case)
  then obtain r3 where u: "unify (tsubst \<theta>\<^sub>2 (tsubst \<theta>\<^sub>1 A)) (TEnv (\<lbrace>x : tsubst \<theta>\<^sub>2 (fst \<theta>\<^sub>1 \<alpha>)\<rbrace> snd \<theta>\<^sub>2 \<rho>)) V\<^sub>2 r3"
    and rr: "r = map_option (\<lambda>(\<theta>\<^sub>3, V\<^sub>3). (\<theta>\<^sub>1 \<circ>\<^sub>s \<theta>\<^sub>2 \<circ>\<^sub>s \<theta>\<^sub>3, V\<^sub>3)) r3"
    by blast
  have XA: "ftv A \<subseteq> ?X1 \<union> ?Z" by blast
  have uA: "tsubst \<nu> (tsubst \<theta>\<^sub>2 (tsubst \<theta>\<^sub>1 A)) = TEnv (\<lbrace>x : A'\<rbrace> H)"
  proof -
    have "tsubst \<nu> (tsubst \<theta>\<^sub>2 (tsubst \<theta>\<^sub>1 A)) = tsubst (\<theta>\<^sub>1 \<circ>\<^sub>s \<theta>\<^sub>2 \<circ>\<^sub>s \<nu>) A" by (simp add: tsubst_scomp)
    also have "\<dots> = tsubst ?\<tau>1 A"
    proof (rule sagree_tsubst, intro ballI)
      fix w
      assume "w \<in> ftv A"
      then have "w \<in> ?X1 \<union> ?Z" using XA by blast
      with m12 have "vimg ?\<tau>1 w = tsubst \<nu> (vimg (\<theta>\<^sub>1 \<circ>\<^sub>s \<theta>\<^sub>2) w)" by blast
      then show "vimg (\<theta>\<^sub>1 \<circ>\<^sub>s \<theta>\<^sub>2 \<circ>\<^sub>s \<nu>) w = vimg ?\<tau>1 w" by simp
    qed
    also have "\<dots> = TEnv (\<lbrace>x : A'\<rbrace> H)" by (simp only: eA \<tau>A)
    finally show ?thesis .
  qed
  have uB: "tsubst \<nu> (TEnv (\<lbrace>x : tsubst \<theta>\<^sub>2 (fst \<theta>\<^sub>1 \<alpha>)\<rbrace> snd \<theta>\<^sub>2 \<rho>)) = TEnv (\<lbrace>x : A'\<rbrace> H)"
  proof -
    have \<alpha>X: "Inl \<alpha> \<in> ?X1 \<union> ?Z" by simp
    have "vimg ?\<tau>1 (Inl \<alpha>) = tsubst \<nu> (vimg (\<theta>\<^sub>1 \<circ>\<^sub>s \<theta>\<^sub>2) (Inl \<alpha>))" using m12 \<alpha>X by blast
    then have a: "tsubst \<nu> (tsubst \<theta>\<^sub>2 (fst \<theta>\<^sub>1 \<alpha>)) = A'" using \<alpha>\<gamma> by simp
    have "vimg ?\<tau>1 (Inr \<rho>) = tsubst \<nu> (vimg (\<theta>\<^sub>1 \<circ>\<^sub>s \<theta>\<^sub>2) (Inr \<rho>))" using m12 \<rho>X by blast
    then have b: "esubst \<nu> (snd \<theta>\<^sub>2 \<rho>) = H" using \<theta>1\<rho> by simp
    have x\<rho>2: "x |\<in>| pvar (erow (snd \<theta>\<^sub>2 \<rho>))"
    proof -
      have "pvar \<rho> |\<subseteq>| pvar (erow (snd \<theta>\<^sub>2 \<rho>))" using v\<theta>2 by (rule valid_substD(4))
      then show ?thesis using px by auto
    qed
    have "esubst \<nu> (\<lbrace>x : tsubst \<theta>\<^sub>2 (fst \<theta>\<^sub>1 \<alpha>)\<rbrace> snd \<theta>\<^sub>2 \<rho>) =
        \<lbrace>x : tsubst \<nu> (tsubst \<theta>\<^sub>2 (fst \<theta>\<^sub>1 \<alpha>))\<rbrace> esubst \<nu> (snd \<theta>\<^sub>2 \<rho>)"
      using v\<nu> x\<rho>2 by (rule esubst_ext)
    also have "\<dots> = \<lbrace>x : A'\<rbrace> H" by (simp only: a b)
    finally show ?thesis by (simp only: tsubst_TEnv)
  qed
  have unif: "ty_unifier \<nu> (tsubst \<theta>\<^sub>2 (tsubst \<theta>\<^sub>1 A)) (TEnv (\<lbrace>x : tsubst \<theta>\<^sub>2 (fst \<theta>\<^sub>1 \<alpha>)\<rbrace> snd \<theta>\<^sub>2 \<rho>))"
    unfolding ty_unifier_def using v\<nu> by (simp only: uA uB simp_thms)
  have U: "valid_ty (tsubst \<theta>\<^sub>2 (tsubst \<theta>\<^sub>1 A))" "valid_ty (TEnv (\<lbrace>x : tsubst \<theta>\<^sub>2 (fst \<theta>\<^sub>1 \<alpha>)\<rbrace> snd \<theta>\<^sub>2 \<rho>))"
    "ftv (tsubst \<theta>\<^sub>2 (tsubst \<theta>\<^sub>1 A)) \<union> ftv (TEnv (\<lbrace>x : tsubst \<theta>\<^sub>2 (fst \<theta>\<^sub>1 \<alpha>)\<rbrace> snd \<theta>\<^sub>2 \<rho>)) \<subseteq> fset V\<^sub>2"
    using I(3)[OF res1 res2] by blast+
  obtain \<theta>\<^sub>3 V\<^sub>3 where r3S: "r3 = Some (\<theta>\<^sub>3, V\<^sub>3)" and mg: "more_general_on \<theta>\<^sub>3 \<nu> (fset V\<^sub>2)"
    using Theorem_5_on_used[OF U unif u] by blast
  then obtain \<mu> where v\<mu>: "valid_subst \<mu>" and m3: "\<forall>w \<in> fset V\<^sub>2. vimg \<nu> w = tsubst \<mu> (vimg \<theta>\<^sub>3 w)"
    unfolding more_general_on_iff by blast
  have XX: "?X \<subseteq> ?X1 \<union> ?Z" by blast
  have m12X: "\<forall>v \<in> ?X. vimg ?\<tau>1 v = tsubst \<nu> (vimg (\<theta>\<^sub>1 \<circ>\<^sub>s \<theta>\<^sub>2) v)" using m12 XX by blast
  have sub3: "\<forall>v \<in> ?X. ftv (vimg (\<theta>\<^sub>1 \<circ>\<^sub>s \<theta>\<^sub>2) v) \<subseteq> fset V\<^sub>2"
  proof
    fix v
    assume "v \<in> ?X"
    then have "v \<in> fset V" using EV AV by blast
    then have "v \<in> fset V\<^sub>2" using VV1 VV2 by auto
    moreover have "ftv (vimg (\<theta>\<^sub>1 \<circ>\<^sub>s \<theta>\<^sub>2) v) \<subseteq> insert v (svar (\<theta>\<^sub>1 \<circ>\<^sub>s \<theta>\<^sub>2))" by (rule ftv_vimg_svar)
    moreover have "svar (\<theta>\<^sub>1 \<circ>\<^sub>s \<theta>\<^sub>2) \<subseteq> svar \<theta>\<^sub>1 \<union> svar \<theta>\<^sub>2" by (rule svar_scomp)
    ultimately show "ftv (vimg (\<theta>\<^sub>1 \<circ>\<^sub>s \<theta>\<^sub>2) v) \<subseteq> fset V\<^sub>2" using s1V s2V VV2 by blast
  qed
  have m: "\<forall>v \<in> ?X. vimg ?\<tau>1 v = tsubst \<mu> (vimg (\<theta>\<^sub>1 \<circ>\<^sub>s \<theta>\<^sub>2 \<circ>\<^sub>s \<theta>\<^sub>3) v)"
    by (rule mg_compose_on[OF m12X m3 sub3])
  have fin: "\<forall>v \<in> ?X. vimg \<tau> v = tsubst \<mu> (vimg (\<theta>\<^sub>1 \<circ>\<^sub>s \<theta>\<^sub>2 \<circ>\<^sub>s \<theta>\<^sub>3) v)"
  proof
    fix v
    assume v: "v \<in> ?X"
    have "v \<in> fset V" using v EV AV by blast
    then have "vimg ?\<tau>1 v = vimg \<tau> v" by (rule ag1)
    moreover have "vimg ?\<tau>1 v = tsubst \<mu> (vimg (\<theta>\<^sub>1 \<circ>\<^sub>s \<theta>\<^sub>2 \<circ>\<^sub>s \<theta>\<^sub>3) v)" using m v by blast
    ultimately show "vimg \<tau> v = tsubst \<mu> (vimg (\<theta>\<^sub>1 \<circ>\<^sub>s \<theta>\<^sub>2 \<circ>\<^sub>s \<theta>\<^sub>3) v)" by simp
  qed
  have "r = Some (\<theta>\<^sub>1 \<circ>\<^sub>s \<theta>\<^sub>2 \<circ>\<^sub>s \<theta>\<^sub>3, V\<^sub>3)" using rr r3S by simp
  with v\<mu> fin show "\<exists>\<theta> V' \<mu>. r = Some (\<theta>, V') \<and> valid_subst \<mu> \<and>
      (\<forall>v \<in> (ftv_env E - Inl ` fset As) \<union> ftv A. vimg \<tau> v = tsubst \<mu> (vimg \<theta> v))"
    by blast
qed

subsection \<open>Theorem 9 for terms without environment composition\<close>

theorem complete_comp_free: "comp_free M \<Longrightarrow> complete_for M"
proof (induction M)
  case (Var x)
  show ?case by (rule complete_Var)
next
  case (Lam x M)
  then have "complete_for M" by simp
  then show ?case by (rule complete_Lam)
next
  case (App M N)
  then have "complete_for M" and "complete_for N" by simp_all
  then show ?case by (rule complete_App)
next
  case Id
  show ?case by (rule complete_Id)
next
  case (Comp M N)
  then show ?case by simp
next
  case (Extn M x N)
  then have "complete_for M" and "complete_for N" by simp_all
  then show ?case by (rule complete_Extn)
qed

text \<open>Theorem 9 as stated in the paper, for terms without environment composition (option (P1) of
  note G39): infer terminates (Theorem 6), and every run succeeds with a substitution \<open>\<theta>\<close> such
  that \<open>\<tau> = \<theta>\<mu>\<close> on \<open>Ftv(\<forall>\<alpha>\<^sub>1\<dots>\<forall>\<alpha>\<^sub>n.E) \<union> Ftv(A)\<close> for some \<open>\<mu>\<close>.\<close>

theorem Theorem_9_comp_free:
  assumes cf: "comp_free M" and inv: "infer_inv As E A V" and v\<tau>: "valid_subst \<tau>"
    and As\<tau>: "\<forall>\<alpha> \<in> fset As. Inl \<alpha> \<notin> svar \<tau>"
    and ty: "ssubst_env \<tau> (sforall_set As E) \<triangleright> M : tsubst \<tau> A"
  shows "\<exists>r. infer As E M A V r"
    and "infer As E M A V r \<Longrightarrow> \<exists>\<theta> V' \<mu>. r = Some (\<theta>, V') \<and> valid_subst \<mu> \<and>
      (\<forall>v \<in> (ftv_env E - Inl ` fset As) \<union> ftv A. vimg \<tau> v = tsubst \<mu> (vimg \<theta> v))"
proof -
  show "\<exists>r. infer As E M A V r" using inv by (rule Theorem_6)
  have ty': "sforall_set As (esubst \<tau> E) \<triangleright> M : tsubst \<tau> A"
    using ty by (simp only: ssubst_sforall_set[OF As\<tau>])
  show "\<exists>\<theta> V' \<mu>. r = Some (\<theta>, V') \<and> valid_subst \<mu> \<and>
      (\<forall>v \<in> (ftv_env E - Inl ` fset As) \<union> ftv A. vimg \<tau> v = tsubst \<mu> (vimg \<theta> v))"
    if run: "infer As E M A V r"
  proof -
    obtain \<theta> V' \<mu> where "r = Some (\<theta>, V')" and "valid_subst \<mu>"
      and "\<forall>v \<in> (ftv_env E - Inl ` fset As) \<union> ftv A. vimg \<tau> v = tsubst \<mu> (vimg \<theta> v)"
      by (rule complete_forD[OF complete_comp_free[OF cf] inv v\<tau> As\<tau> ty' run])
    then show ?thesis by blast
  qed
qed

text \<open>The second part of Theorem 9: for \<open>\<tau>\<close> the identity, \<open>\<theta>\<mu>\<close> is the identity on
  \<open>Ftv(\<forall>\<alpha>\<^sub>1\<dots>\<forall>\<alpha>\<^sub>n.E) \<union> Ftv(A)\<close>.\<close>

corollary Theorem_9_comp_free_id:
  assumes cf: "comp_free M" and inv: "infer_inv As E A V"
    and ty: "sforall_set As E \<triangleright> M : A" and run: "infer As E M A V r"
  shows "\<exists>\<theta> V' \<mu>. r = Some (\<theta>, V') \<and> valid_subst \<mu> \<and>
    (\<forall>v \<in> (ftv_env E - Inl ` fset As) \<union> ftv A. tsubst \<mu> (vimg \<theta> v) = var_ty v)"
proof -
  have As: "\<forall>\<alpha> \<in> fset As. Inl \<alpha> \<notin> svar id_subst" by (simp add: svar_def sdom_def id_subst_def)
  have ty': "ssubst_env id_subst (sforall_set As E) \<triangleright> M : tsubst id_subst A" using ty by simp
  obtain \<theta> V' \<mu> where rS: "r = Some (\<theta>, V')" and v\<mu>: "valid_subst \<mu>"
    and m: "\<forall>v \<in> (ftv_env E - Inl ` fset As) \<union> ftv A. vimg id_subst v = tsubst \<mu> (vimg \<theta> v)"
    using Theorem_9_comp_free(2)[OF cf inv valid_id_subst As ty' run] by blast
  have "\<forall>v \<in> (ftv_env E - Inl ` fset As) \<union> ftv A. tsubst \<mu> (vimg \<theta> v) = var_ty v"
  proof
    fix v
    assume "v \<in> (ftv_env E - Inl ` fset As) \<union> ftv A"
    with m have "vimg id_subst v = tsubst \<mu> (vimg \<theta> v)" by blast
    moreover have "vimg id_subst v = var_ty v" by (cases v) (simp_all add: id_subst_def)
    ultimately show "tsubst \<mu> (vimg \<theta> v) = var_ty v" by simp
  qed
  with rS v\<mu> show ?thesis by blast
qed

subsection \<open>Theorem 10 for terms without environment composition\<close>

text \<open>The collection of the quantifiers commutes with substitutions (the equation
  \<open>collect(\<Gamma>\<tau>) = (collect(\<Gamma>))\<tau>\<close> of the proof of Theorem 10; the bound indices are not
  renamed by substitutions, note G24).\<close>

lemma qcollect_epsubst: "qcollect (epsubst \<theta> \<Gamma>) = ssubst_env \<theta> (qcollect \<Gamma>)"
proof (cases \<Gamma>)
  case (EP m \<rho>)
  have "fmmap_keys (\<lambda>x \<sigma>. srename (\<lambda>i. prod_encode (x, i)) \<sigma>) (fmmap (ssubst \<theta>) m ++\<^sub>f fmmap smono (ebinds (snd \<theta> \<rho>))) =
      fmmap (ssubst \<theta>) (fmmap_keys (\<lambda>x \<sigma>. srename (\<lambda>i. prod_encode (x, i)) \<sigma>) m) ++\<^sub>f fmmap smono (ebinds (snd \<theta> \<rho>))"
    by (rule fmap_ext) (auto simp: ssubst_srename map_option_case split: option.splits)
  then show ?thesis using EP by simp
qed

text \<open>Theorem 10 for terms without environment composition.  The hypothesis
  \<open>collect(\<Gamma>) = \<forall>\<alpha>\<^sub>1\<dots>\<forall>\<alpha>\<^sub>n.E\<close> up to renaming of the bound variables is used in the form
  \<open>\<forall>\<alpha>\<^sub>1\<dots>\<forall>\<alpha>\<^sub>n.E \<preceq>\<^sub>e collect(\<Gamma>)\<close>, which is what Lemma 3 needs.\<close>

theorem Theorem_10_comp_free:
  assumes cf: "comp_free M" and ty: "epsubst \<tau> \<Gamma> \<turnstile> M : ug (smono (tsubst \<tau> A))"
    and coll: "sforall_set As E \<preceq>\<^sub>e qcollect \<Gamma>"
    and inv: "infer_inv As E A V" and v\<tau>: "valid_subst \<tau>" and As\<tau>: "\<forall>\<alpha> \<in> fset As. Inl \<alpha> \<notin> svar \<tau>"
  shows "\<exists>r. infer As E M A V r"
    and "infer As E M A V r \<Longrightarrow> \<exists>\<theta> V' \<mu>. r = Some (\<theta>, V') \<and> valid_subst \<mu> \<and>
      (\<forall>v \<in> (ftv_env E - Inl ` fset As) \<union> ftv A. vimg \<tau> v = tsubst \<mu> (vimg \<theta> v))"
proof -
  have T: "tsubst \<tau> A \<in> uinsts (ug (smono (tsubst \<tau> A)))"
    by (auto simp: sinsts_def intro: exI[of _ "\<lambda>_. TVar 0"])
  have "qcollect (epsubst \<tau> \<Gamma>) \<triangleright> M : tsubst \<tau> A" using ty T by (rule Lemma_6_inst)
  then have t1: "ssubst_env \<tau> (qcollect \<Gamma>) \<triangleright> M : tsubst \<tau> A" by (simp only: qcollect_epsubst)
  have le: "ssubst_env \<tau> (sforall_set As E) \<preceq>\<^sub>e ssubst_env \<tau> (qcollect \<Gamma>)"
    using Lemma_2_gen[OF coll v\<tau>] by simp
  have "ssubst_env \<tau> (sforall_set As E) \<triangleright> M : tsubst \<tau> A" using t1 le by (rule Lemma_3)
  note T9 = Theorem_9_comp_free[OF cf inv v\<tau> As\<tau> this]
  show "\<exists>r. infer As E M A V r" by (rule T9(1))
  show "\<exists>\<theta> V' \<mu>. r = Some (\<theta>, V') \<and> valid_subst \<mu> \<and>
      (\<forall>v \<in> (ftv_env E - Inl ` fset As) \<union> ftv A. vimg \<tau> v = tsubst \<mu> (vimg \<theta> v))"
    if "infer As E M A V r"
    using that by (rule T9(2))
qed

end
