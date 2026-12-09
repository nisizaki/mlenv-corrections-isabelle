theory Infer
  imports Unify Subject_Reduction
begin

section \<open>The type-inference algorithm infer (Sections 5.2--5.4, part 2)\<close>

text \<open>
  Definition 25, Theorem 6, Lemma 9 and Theorems 7--10 of \<^verbatim>\<open>md/5-2-revised2.md\<close>,
  \<^verbatim>\<open>md/5-3-revised2.md\<close> and \<^verbatim>\<open>md/5-4-revised2.md\<close> (notes H16--H22, and notes G31--G40 of
  part 1).  Lemma 8 is in theory \<open>Syntax_Directed\<close>, and the examples of Section 5.2 are in
  theory \<open>Infer_Examples\<close>.

  As in part 1, the finite set \<open>V\<close> of the type variables already used replaces the set \<open>\<V>\<close> of
  the fresh ones, and the algorithm is a nondeterministic relation: \<open>infer As E M A V r\<close> says
  that \<open>r\<close> is a possible result of \<open>infer({\<nu>\<^sub>1, \<dots>, \<nu>\<^sub>n}, E, M, A, V)\<close>, with
  \<open>As = {\<nu>\<^sub>1, \<dots>, \<nu>\<^sub>n}\<close>; \<open>r\<close> is \<open>Some (\<theta>, V')\<close> for an output and \<open>None\<close> for failure.  The fresh
  variables of each case are any variables outside \<open>V\<close>, and they are added to it.  In part 2
  the quantified set \<open>As\<close> contains variables of both kinds (note H16), and the context
  \<open>\<forall>\<nu>\<^sub>1\<dots>\<forall>\<nu>\<^sub>n.E\<close> is \<open>sforall_set As E\<close>: the quantified variables are the names of the bound
  variables, as in the closure (Definition 19).

  Unlike part 1, Theorems 9 and 10 hold for all terms (notes H20 and H21).  The case \<open>M \<circ> N\<close> of
  Theorem 9 uses the monotonicity of the closure under type substitutions
  (\<open>closure_ssubst_mono\<close>, notes H9 and H20).

  The theory \<open>Unify\<close> brings in the metric spaces of \<open>Real_Vector_Spaces\<close> (through the base
  session), so here \<open>dist\<close> is Definition 21 (theory \<open>Syntax_Directed\<close>) and the metric is
  \<open>dist_class.dist\<close>; the formalization does not use the metric.  The notation \<open>\<turnstile>\<close> of the
  simple typing of the base session, which the base theory \<open>Unification\<close> brings back, is
  removed again, as in theory \<open>ML_Typing\<close>.
\<close>

no_notation typing ("_ \<turnstile> _ : _" [51, 51, 51] 50)

subsection \<open>The outermost-quantified environment type \<open>\<forall>\<nu>\<^sub>1\<dots>\<forall>\<nu>\<^sub>n.E\<close>\<close>

text \<open>\<open>sforall_set As E\<close> is \<open>\<forall>\<nu>\<^sub>1\<dots>\<forall>\<nu>\<^sub>n.E\<close> for the finite set \<open>As = {\<nu>\<^sub>1, \<dots>, \<nu>\<^sub>n}\<close> of variables of
  both kinds: each \<open>\<nu>\<^sub>i\<close> is the name of its bound variable (\<open>sgen\<close>), as in \<open>sforall_env\<close>
  (Definition 17) and the closure.\<close>

definition sforall_set :: "(tvar + evar) fset \<Rightarrow> envty \<Rightarrow> senv" where
  "sforall_set As E = sgen_env (fset As) (smono_env E)"

lemma sforall_set_SE:
  "sforall_set As E = SE (fmmap (sgen (fset As)) (fmmap smono (ebinds E)))
     (if Inr (erow E) \<in> fset As then TBnd (erow E) else TFree (erow E))"
  by (cases E) (simp add: sforall_set_def gen_emap_def)

lemma valid_sforall_set [simp]: "valid_senv (sforall_set As E) \<longleftrightarrow> valid_env E"
  unfolding sforall_set_def by (simp add: valid_sclose_map_env)

lemma Ftv_sforall_set: "Ftv_env (sforall_set As E) = ftv_env E - fset As"
proof -
  have "Ftv_env (sforall_set As E) = Ftv_env (smono_env E) - Inl ` {\<alpha>. Inl \<alpha> \<in> fset As} -
      Inr ` {\<rho>. Inr \<rho> \<in> fset As}"
    by (simp add: sforall_set_def)
  also have "\<dots> = ftv_env E - fset As"
  proof -
    have "Inl ` {\<alpha>. Inl \<alpha> \<in> S} \<union> Inr ` {\<rho>. Inr \<rho> \<in> S} = S" for S :: "(tvar + evar) set"
    proof
      show "S \<subseteq> Inl ` {\<alpha>. Inl \<alpha> \<in> S} \<union> Inr ` {\<rho>. Inr \<rho> \<in> S}"
      proof
        fix v assume "v \<in> S"
        then show "v \<in> Inl ` {\<alpha>. Inl \<alpha> \<in> S} \<union> Inr ` {\<rho>. Inr \<rho> \<in> S}" by (cases v) auto
      qed
    qed auto
    then show ?thesis by (simp only: Ftv_env_smono) blast
  qed
  finally show ?thesis .
qed

lemma sinst_env_sforall_set: "sinst_env \<phi> (sforall_set As E) = esubst (srestrict \<phi> (fset As)) E"
  unfolding sforall_set_def by (rule sinst_env_sgen)

lemma closure_sforall_set: "closure H F = sforall_set (Abs_fset (clos_vars H F)) H"
  by (simp add: closure_def sforall_set_def Abs_fset_inverse)

lemma ssubst_sforall_set:
  assumes "\<forall>v \<in> fset As. v \<notin> svar \<theta>"
  shows "ssubst_env \<theta> (sforall_set As E) = sforall_set As (esubst \<theta> E)"
proof -
  have "ssubst_env \<theta> (sgen_env (fset As) (smono_env E)) =
      sgen_env (fset As) (ssubst_env \<theta> (smono_env E))"
    by (rule ssubst_sclose_map(2)) (use assms in \<open>auto simp: gen_tmap_def gen_emap_def split: if_splits\<close>)
  then show ?thesis by (simp add: sforall_set_def)
qed

text \<open>The condition of Definition 17 (note H16): a quantified tail does not occur in the
  bindings.\<close>

lemma tail_only_sforall_set:
  "tail_only (sforall_set As E) \<longleftrightarrow>
     (Inr (erow E) \<in> fset As \<longrightarrow> (\<forall>x A. elookup E x = Some A \<longrightarrow> Inr (erow E) \<notin> ftv A))"
proof (cases "Inr (erow E) \<in> fset As")
  case q: True
  have lk: "fmlookup (fmmap (sgen (fset As)) (fmmap smono (ebinds E))) x =
      map_option (\<lambda>A. sgen (fset As) (smono A)) (elookup E x)" for x
    by (simp add: option.map_comp o_def)
  have "tail_only (sforall_set As E) \<longleftrightarrow>
      (\<forall>x s. fmlookup (fmmap (sgen (fset As)) (fmmap smono (ebinds E))) x = Some s \<longrightarrow> Inr (erow E) \<notin> Btv s)"
    by (simp only: sforall_set_SE q if_True tail_only_TBnd)
  also have "\<dots> \<longleftrightarrow> (\<forall>x A. elookup E x = Some A \<longrightarrow> Inr (erow E) \<notin> ftv A)"
  proof
    assume L: "\<forall>x s. fmlookup (fmmap (sgen (fset As)) (fmmap smono (ebinds E))) x = Some s \<longrightarrow>
      Inr (erow E) \<notin> Btv s"
    show "\<forall>x A. elookup E x = Some A \<longrightarrow> Inr (erow E) \<notin> ftv A"
    proof (intro allI impI)
      fix x A
      assume "elookup E x = Some A"
      then have "fmlookup (fmmap (sgen (fset As)) (fmmap smono (ebinds E))) x = Some (sgen (fset As) (smono A))"
        by (simp add: lk)
      with L have "Inr (erow E) \<notin> Btv (sgen (fset As) (smono A))" by blast
      with q show "Inr (erow E) \<notin> ftv A" by (simp add: Btv_sgen_smono)
    qed
  next
    assume R: "\<forall>x A. elookup E x = Some A \<longrightarrow> Inr (erow E) \<notin> ftv A"
    show "\<forall>x s. fmlookup (fmmap (sgen (fset As)) (fmmap smono (ebinds E))) x = Some s \<longrightarrow>
      Inr (erow E) \<notin> Btv s"
    proof (intro allI impI)
      fix x s
      assume "fmlookup (fmmap (sgen (fset As)) (fmmap smono (ebinds E))) x = Some s"
      then obtain A where "elookup E x = Some A" and "s = sgen (fset As) (smono A)" by (auto simp: lk)
      with R show "Inr (erow E) \<notin> Btv s" by (simp add: Btv_sgen_smono)
    qed
  qed
  finally show ?thesis using q by simp
next
  case False
  then show ?thesis by (simp add: sforall_set_SE)
qed

lemma tail_only_sforall_set_esubst:
  assumes "tail_only (sforall_set As E)" and "\<forall>v \<in> fset As. v \<notin> svar \<theta>"
  shows "tail_only (sforall_set As (esubst \<theta> E))"
proof -
  have "tail_only (ssubst_env \<theta> (sforall_set As E))" using assms(1) by (rule tail_only_ssubst)
  then show ?thesis by (simp only: ssubst_sforall_set[OF assms(2)])
qed

lemma sforall_set_mono:
  assumes "fset As \<subseteq> fset Bs"
  shows "sforall_set Bs H \<preceq>\<^sub>e sforall_set As H"
  unfolding gen_inst_env_iff
proof
  fix E
  assume "E \<in> sinsts_env (sforall_set As H)"
  then obtain \<phi> where \<phi>: "valid_inst \<phi>" and E: "E = sinst_env \<phi> (sforall_set As H)"
    unfolding sinsts_env_def by blast
  let ?\<psi> = "srestrict \<phi> (fset As)"
  have "E = sinst_env ?\<psi> (sforall_set Bs H)"
    using E srestrict_srestrict_sub[OF assms, of \<phi>] by (simp add: sinst_env_sforall_set)
  moreover have "valid_inst ?\<psi>" using \<phi> by (rule valid_inst_srestrict)
  ultimately show "E \<in> sinsts_env (sforall_set Bs H)"
    unfolding sinsts_env_def by blast
qed

lemma sforall_set_empty [simp]: "sforall_set {||} F = smono_env F"
  unfolding sforall_set_def by (rule sclose_map_env_idle) (simp_all add: gen_tmap_def gen_emap_def)

lemma sforall_set_ext:
  assumes "sforall_set As E = SE m t"
  shows "sforall_set As (\<lbrace>x : T\<rbrace> E) = SE (fmupd x (sgen (fset As) (smono T)) m) t"
proof -
  obtain m0 \<rho> where E: "E = Env m0 \<rho>" by (cases E)
  show ?thesis
  proof (cases "Inr \<rho> \<in> fset As")
    case q: True
    from assms q have m: "m = fmmap (sgen (fset As)) (fmmap smono m0)" and t: "t = TBnd \<rho>"
      by (simp_all add: E sforall_set_SE)
    show ?thesis using q by (simp add: E sforall_set_SE m t fmmap_fmupd)
  next
    case q: False
    from assms q have m: "m = fmmap (sgen (fset As)) (fmmap smono m0)" and t: "t = TFree \<rho>"
      by (simp_all add: E sforall_set_SE)
    show ?thesis using q by (simp add: E sforall_set_SE m t fmmap_fmupd)
  qed
qed

lemma sgen_idle:
  assumes "\<forall>v \<in> S. v \<notin> ftv T"
  shows "sgen S (smono T) = smono T"
  by (rule sclose_map_smono_idle) (use assms in \<open>auto simp: gen_tmap_def gen_emap_def\<close>)

text \<open>The quantification depends only on the quantified variables that occur.\<close>

lemma sgen_smono_cong:
  "(\<And>v. v \<in> ftv T \<Longrightarrow> v \<in> S \<longleftrightarrow> v \<in> S') \<Longrightarrow> sgen S (smono T) = sgen S' (smono T)"
  and sgen_smono_env_cong:
  "(\<And>v. v \<in> ftv_env E \<Longrightarrow> v \<in> S \<longleftrightarrow> v \<in> S') \<Longrightarrow> sgen_env S (smono_env E) = sgen_env S' (smono_env E)"
proof (induction T and E)
  case (TVar \<alpha>)
  have "Inl \<alpha> \<in> S \<longleftrightarrow> Inl \<alpha> \<in> S'" by (rule TVar.prems) simp
  then show ?case by (simp add: gen_tmap_def)
next
  case (TEnv E)
  have "sgen_env S (smono_env E) = sgen_env S' (smono_env E)"
    by (rule TEnv.IH) (rule TEnv.prems, simp)
  then show ?case by simp
next
  case (TFun A B)
  have "sgen S (smono A) = sgen S' (smono A)" by (rule TFun.IH(1)) (rule TFun.prems, simp)
  moreover have "sgen S (smono B) = sgen S' (smono B)" by (rule TFun.IH(2)) (rule TFun.prems, simp)
  ultimately show ?case by simp
next
  case (Env m \<rho>)
  have "fmmap (\<lambda>A. sgen S (smono A)) m = fmmap (\<lambda>A. sgen S' (smono A)) m"
  proof (rule fmap.map_cong0)
    fix A
    assume A: "A \<in> fmran' m"
    have sub: "ftv A \<subseteq> ftv_env (Env m \<rho>)" using A by (rule ftv_sub_ftv_env)
    show "sgen S (smono A) = sgen S' (smono A)"
      by (rule Env.IH[OF A]) (rule Env.prems, use sub in blast)
  qed
  moreover have "Inr \<rho> \<in> S \<longleftrightarrow> Inr \<rho> \<in> S'" by (rule Env.prems) simp
  ultimately show ?case by (simp add: fmap.map_comp o_def gen_emap_def)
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

lemma svar_scomp_As:
  assumes "\<forall>v \<in> fset As. v \<notin> svar \<theta>" and "\<forall>v \<in> fset As. v \<notin> svar \<tau>"
  shows "\<forall>v \<in> fset As. v \<notin> svar (\<theta> \<circ>\<^sub>s \<tau>)"
  using assms svar_scomp[of \<theta> \<tau>] by blast

subsection \<open>The renaming of the quantified variables\<close>

text \<open>In the cases \<open>x\<close> and \<open>id\<close> of Definition 25, the quantified variables are renamed to fresh
  ones by an injective \<open>h\<close> that keeps the kind and the prohibited variables (note H16):
  \<open>E[\<nu>\<^sub>i := \<nu>'\<^sub>i]\<close> is \<open>esubst (rsubst As h) E\<close>.\<close>

definition fresh_ren :: "(tvar + evar) fset \<Rightarrow> (tvar + evar) fset \<Rightarrow> (tvar + evar \<Rightarrow> tvar + evar) \<Rightarrow> bool" where
  "fresh_ren As V h \<longleftrightarrow> inj_on h (fset As) \<and> (\<forall>v \<in> fset As. h v |\<notin>| V \<and> gen_name_ok v (h v))"

definition rsubst :: "(tvar + evar) fset \<Rightarrow> (tvar + evar \<Rightarrow> tvar + evar) \<Rightarrow> subst" where
  "rsubst As h = (\<lambda>\<alpha>. if Inl \<alpha> \<in> fset As then var_ty (h (Inl \<alpha>)) else TVar \<alpha>,
     \<lambda>\<rho>. if Inr \<rho> \<in> fset As then (case h (Inr \<rho>) of Inr \<rho>' \<Rightarrow> Env fmempty \<rho>' | Inl _ \<Rightarrow> Env fmempty \<rho>)
       else Env fmempty \<rho>)"

lemma gen_name_ok_refl [simp]: "gen_name_ok v v"
  by (cases v) simp_all

lemma vimg_rsubst:
  assumes "\<forall>v \<in> fset As. gen_name_ok v (h v)"
  shows "vimg (rsubst As h) v = (if v \<in> fset As then var_ty (h v) else var_ty v)"
proof (cases v)
  case (Inl \<alpha>)
  then show ?thesis by (simp add: rsubst_def)
next
  case (Inr \<rho>)
  show ?thesis
  proof (cases "v \<in> fset As")
    case True
    with assms Inr obtain \<rho>' where "h v = Inr \<rho>'" by (auto simp: gen_name_ok_iff)
    with True Inr show ?thesis by (simp add: rsubst_def)
  next
    case False
    with Inr show ?thesis by (simp add: rsubst_def)
  qed
qed

lemma sdom_rsubst: "\<forall>v \<in> fset As. gen_name_ok v (h v) \<Longrightarrow> sdom (rsubst As h) \<subseteq> fset As"
  by (auto simp: in_sdom_vimg vimg_rsubst split: if_splits)

lemma valid_var_ty [simp]: "valid_ty (var_ty v)"
  by (cases v) simp_all

lemma valid_rsubst:
  assumes ok: "\<forall>v \<in> fset As. gen_name_ok v (h v)"
  shows "valid_subst (rsubst As h)"
proof -
  have fin: "finite (sdom (rsubst As h))" by (rule finite_subset[OF sdom_rsubst[OF ok]]) simp
  have "valid_ty (fst (rsubst As h) \<alpha>)" for \<alpha> by (simp add: rsubst_def)
  moreover have "valid_env (snd (rsubst As h) \<rho>) \<and> edom (snd (rsubst As h) \<rho>) |\<inter>| pvar \<rho> = {||} \<and>
      pvar \<rho> |\<subseteq>| pvar (erow (snd (rsubst As h) \<rho>))" for \<rho>
  proof (cases "Inr \<rho> \<in> fset As")
    case True
    with ok obtain \<rho>' where h: "h (Inr \<rho>) = Inr \<rho>'" and p: "pvar \<rho>' = pvar \<rho>"
      by (fastforce simp: gen_name_ok_iff)
    then show ?thesis using True by (simp add: rsubst_def)
  next
    case False
    then show ?thesis by (simp add: rsubst_def)
  qed
  ultimately show ?thesis using fin by (simp add: valid_subst_def)
qed

lemma ftv_rsubst:
  assumes ok: "\<forall>v \<in> fset As. gen_name_ok v (h v)"
  shows "ftv (tsubst (rsubst As h) T) \<subseteq> (ftv T - fset As) \<union> h ` fset As"
    and "ftv_env (esubst (rsubst As h) E) \<subseteq> (ftv_env E - fset As) \<union> h ` fset As"
proof -
  have img: "ftv (vimg (rsubst As h) v) \<subseteq> (if v \<in> fset As then {h v} else {v})" for v
    by (simp add: vimg_rsubst[OF ok])
  show "ftv (tsubst (rsubst As h) T) \<subseteq> (ftv T - fset As) \<union> h ` fset As"
    using ftv_tsubst[of "rsubst As h" T] img by (fastforce split: if_splits)
  show "ftv_env (esubst (rsubst As h) E) \<subseteq> (ftv_env E - fset As) \<union> h ` fset As"
    using ftv_esubst[of "rsubst As h" E] img by (fastforce split: if_splits)
qed

lemma fresh_ren_exists:
  obtains h where "fresh_ren As V h"
proof -
  let ?h = "ren_var (fset V)"
  have "inj_on ?h (fset As)" using inj_ren_var by (rule inj_on_subset) simp
  moreover have "?h v |\<notin>| V" for v using ren_var_notin[of "fset V" v] by simp
  moreover have "gen_name_ok v (?h v)" for v by (cases v) (simp_all add: ren_var_def)
  ultimately show ?thesis by (intro that[of ?h]) (simp add: fresh_ren_def)
qed

subsection \<open>Definition 25: the algorithm infer\<close>

text \<open>
  The cases of Definition 25 as revised by notes G31--G33 of part 1 and note H16.
  \<^item> In the cases \<open>x\<close> and \<open>id\<close>, the quantified variables of both kinds are renamed to fresh ones
    (\<open>fresh_ren\<close>, \<open>rsubst\<close>), environment type variables to ones with the same prohibited
    variables.
  \<^item> In the case \<open>\<lambda>x.M'\<close> the context \<open>{x : \<alpha>}E'\<close> is \<open>\<lbrace>x : TVar \<alpha>\<rbrace> env_drop x E\<close>.  If \<open>E\<close> has no
    \<open>x\<close>-binding and \<open>x \<in> PVar(\<rho>')\<close> for its tail \<open>\<rho>'\<close>, the result is failure.  Otherwise, if \<open>\<rho>'\<close> is
    not quantified, the substitution \<open>[\<rho>' := {x : \<gamma>}\<rho>]\<close> is
    \<open>esingle (erow E) (\<lbrace>x : TVar \<gamma>\<rbrace> Env fmempty \<rho>)\<close>, with \<open>PVar(\<rho>) = PVar(\<rho>') \<union> {x}\<close> (note G31).
    If \<open>\<rho>'\<close> is quantified (rule \<open>LamQ\<close>, note H16), the body is inferred in
    \<open>{x\<^sub>1 : A\<^sub>1}\<cdots>{x\<^sub>k : A\<^sub>k}{x : \<alpha>}\<rho>\<close> (\<open>\<lbrace>x : TVar \<alpha>\<rbrace> Env (ebinds E) \<rho>\<close>), with the fresh \<open>\<rho>\<close> in place of
    \<open>\<rho>'\<close> in the quantified set.
  \<^item> In the case \<open>M \<circ> N\<close> the quantified set (\<open>comp_qvars\<close>) is the set of the variables of both
    kinds of \<open>\<rho>\<theta>\<^sub>1\<close> that are not in \<open>Ftv(E\<theta>\<^sub>1) - {\<nu>\<^sub>1, \<dots>, \<nu>\<^sub>n}\<close> and occur in exactly one place of
    \<open>\<rho>\<theta>\<^sub>1\<close>, that is, the set of the variables quantified by the closure (note H16).
  The fresh environment type variables have the prohibited variables of note G33.  Each rule
  that ends with a call gives the result of the call, with the substitutions composed; the
  other rules give failure when a call fails.
\<close>

definition comp_qvars :: "(tvar + evar) fset \<Rightarrow> envty \<Rightarrow> subst \<Rightarrow> evar \<Rightarrow> (tvar + evar) fset" where
  "comp_qvars As E \<theta>\<^sub>1 \<rho> = Abs_fset (clos_vars (snd \<theta>\<^sub>1 \<rho>) (ftv_env (esubst \<theta>\<^sub>1 E) - fset As))"

lemma fset_comp_qvars:
  "fset (comp_qvars As E \<theta>\<^sub>1 \<rho>) = clos_vars (snd \<theta>\<^sub>1 \<rho>) (ftv_env (esubst \<theta>\<^sub>1 E) - fset As)"
  by (simp add: comp_qvars_def Abs_fset_inverse)

inductive infer :: "(tvar + evar) fset \<Rightarrow> envty \<Rightarrow> trm \<Rightarrow> ty \<Rightarrow> (tvar + evar) fset \<Rightarrow>
    (subst \<times> (tvar + evar) fset) option \<Rightarrow> bool" where
  Var: "fresh_ren As V h \<Longrightarrow> Inr \<rho> |\<notin>| V |\<union>| h |`| As \<Longrightarrow> pvar \<rho> = {|x|} \<Longrightarrow>
    unify (TEnv (esubst (rsubst As h) E)) (TEnv (\<lbrace>x : A\<rbrace> Env fmempty \<rho>))
      (finsert (Inr \<rho>) (V |\<union>| h |`| As)) r \<Longrightarrow>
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
| LamU: "elookup E x = None \<Longrightarrow> x |\<notin>| pvar (erow E) \<Longrightarrow> Inr (erow E) |\<notin>| As \<Longrightarrow>
    Inl \<alpha> |\<notin>| V \<Longrightarrow> Inl \<beta> |\<notin>| V \<Longrightarrow> Inl \<gamma> |\<notin>| V \<Longrightarrow> \<alpha> \<noteq> \<beta> \<Longrightarrow> \<alpha> \<noteq> \<gamma> \<Longrightarrow> \<beta> \<noteq> \<gamma> \<Longrightarrow>
    Inr \<rho> |\<notin>| V \<Longrightarrow> pvar \<rho> = finsert x (pvar (erow E)) \<Longrightarrow>
    \<sigma> = esingle (erow E) (\<lbrace>x : TVar \<gamma>\<rbrace> Env fmempty \<rho>) \<Longrightarrow>
    infer As (\<lbrace>x : TVar \<alpha>\<rbrace> env_drop x (esubst \<sigma> E)) M (TVar \<beta>)
      (finsert (Inl \<alpha>) (finsert (Inl \<beta>) (finsert (Inl \<gamma>) (finsert (Inr \<rho>) V)))) (Some (\<theta>\<^sub>1, V\<^sub>1)) \<Longrightarrow>
    unify (tsubst \<theta>\<^sub>1 (tsubst \<sigma> C)) (tsubst \<theta>\<^sub>1 (TVar \<alpha> \<rightarrow> TVar \<beta>)) V\<^sub>1 r \<Longrightarrow>
    infer As E (Lam x M) C V (map_option (\<lambda>(\<theta>\<^sub>2, V\<^sub>2). (\<sigma> \<circ>\<^sub>s \<theta>\<^sub>1 \<circ>\<^sub>s \<theta>\<^sub>2, V\<^sub>2)) r)"
| LamU_fail: "elookup E x = None \<Longrightarrow> x |\<notin>| pvar (erow E) \<Longrightarrow> Inr (erow E) |\<notin>| As \<Longrightarrow>
    Inl \<alpha> |\<notin>| V \<Longrightarrow> Inl \<beta> |\<notin>| V \<Longrightarrow> Inl \<gamma> |\<notin>| V \<Longrightarrow> \<alpha> \<noteq> \<beta> \<Longrightarrow> \<alpha> \<noteq> \<gamma> \<Longrightarrow> \<beta> \<noteq> \<gamma> \<Longrightarrow>
    Inr \<rho> |\<notin>| V \<Longrightarrow> pvar \<rho> = finsert x (pvar (erow E)) \<Longrightarrow>
    \<sigma> = esingle (erow E) (\<lbrace>x : TVar \<gamma>\<rbrace> Env fmempty \<rho>) \<Longrightarrow>
    infer As (\<lbrace>x : TVar \<alpha>\<rbrace> env_drop x (esubst \<sigma> E)) M (TVar \<beta>)
      (finsert (Inl \<alpha>) (finsert (Inl \<beta>) (finsert (Inl \<gamma>) (finsert (Inr \<rho>) V)))) None \<Longrightarrow>
    infer As E (Lam x M) C V None"
| LamQ: "elookup E x = None \<Longrightarrow> x |\<notin>| pvar (erow E) \<Longrightarrow> Inr (erow E) |\<in>| As \<Longrightarrow>
    Inl \<alpha> |\<notin>| V \<Longrightarrow> Inl \<beta> |\<notin>| V \<Longrightarrow> \<alpha> \<noteq> \<beta> \<Longrightarrow>
    Inr \<rho> |\<notin>| V \<Longrightarrow> pvar \<rho> = finsert x (pvar (erow E)) \<Longrightarrow>
    infer (finsert (Inr \<rho>) (As |-| {|Inr (erow E)|})) (\<lbrace>x : TVar \<alpha>\<rbrace> Env (ebinds E) \<rho>) M (TVar \<beta>)
      (finsert (Inl \<alpha>) (finsert (Inl \<beta>) (finsert (Inr \<rho>) V))) (Some (\<theta>\<^sub>1, V\<^sub>1)) \<Longrightarrow>
    unify (tsubst \<theta>\<^sub>1 C) (tsubst \<theta>\<^sub>1 (TVar \<alpha> \<rightarrow> TVar \<beta>)) V\<^sub>1 r \<Longrightarrow>
    infer As E (Lam x M) C V (map_option (\<lambda>(\<theta>\<^sub>2, V\<^sub>2). (\<theta>\<^sub>1 \<circ>\<^sub>s \<theta>\<^sub>2, V\<^sub>2)) r)"
| LamQ_fail: "elookup E x = None \<Longrightarrow> x |\<notin>| pvar (erow E) \<Longrightarrow> Inr (erow E) |\<in>| As \<Longrightarrow>
    Inl \<alpha> |\<notin>| V \<Longrightarrow> Inl \<beta> |\<notin>| V \<Longrightarrow> \<alpha> \<noteq> \<beta> \<Longrightarrow>
    Inr \<rho> |\<notin>| V \<Longrightarrow> pvar \<rho> = finsert x (pvar (erow E)) \<Longrightarrow>
    infer (finsert (Inr \<rho>) (As |-| {|Inr (erow E)|})) (\<lbrace>x : TVar \<alpha>\<rbrace> Env (ebinds E) \<rho>) M (TVar \<beta>)
      (finsert (Inl \<alpha>) (finsert (Inl \<beta>) (finsert (Inr \<rho>) V))) None \<Longrightarrow>
    infer As E (Lam x M) C V None"
| Id: "fresh_ren As V h \<Longrightarrow>
    unify (TEnv (esubst (rsubst As h) E)) A (V |\<union>| h |`| As) r \<Longrightarrow>
    infer As E Id A V r"
| Comp: "Inr \<rho> |\<notin>| V \<Longrightarrow> pvar \<rho> = {||} \<Longrightarrow>
    infer As E N (TEnv (Env fmempty \<rho>)) (finsert (Inr \<rho>) V) (Some (\<theta>\<^sub>1, V\<^sub>1)) \<Longrightarrow>
    infer (comp_qvars As E \<theta>\<^sub>1 \<rho>) (snd \<theta>\<^sub>1 \<rho>) M (tsubst \<theta>\<^sub>1 B) V\<^sub>1 r \<Longrightarrow>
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

text \<open>The assumptions of Definition 25 on the inputs (note G33 of part 1 and note H16), in the
  dual convention: the types are well formed, the variables of the inputs are used, no
  quantified variable occurs in \<open>A\<close>, and a quantified tail does not occur in the bindings
  (Definition 17).\<close>

definition infer_inv :: "(tvar + evar) fset \<Rightarrow> envty \<Rightarrow> ty \<Rightarrow> (tvar + evar) fset \<Rightarrow> bool" where
  "infer_inv As E A V \<longleftrightarrow> valid_env E \<and> valid_ty A \<and> fset As \<subseteq> fset V \<and>
     ftv_env E \<subseteq> fset V \<and> ftv A \<subseteq> fset V \<and> (\<forall>v \<in> fset As. v \<notin> ftv A) \<and>
     tail_only (sforall_set As E)"

text \<open>\<open>res_on X V \<theta> V'\<close>: \<open>\<theta>\<close> is valid, the used set grows from \<open>V\<close> to \<open>V'\<close>, the variables of
  \<open>\<theta>\<close> are used, and each of them is in \<open>X\<close> or is a new used variable.  The properties of an
  output of Lemma 9 are \<open>infer_res\<close>, with \<open>X = Ftv(\<forall>\<nu>\<^sub>1\<dots>\<forall>\<nu>\<^sub>n.E) \<union> Ftv(A)\<close>, as in part 1.\<close>

definition res_on :: "(tvar + evar) set \<Rightarrow> (tvar + evar) fset \<Rightarrow> subst \<Rightarrow> (tvar + evar) fset \<Rightarrow> bool" where
  "res_on X V \<theta> V' \<longleftrightarrow> valid_subst \<theta> \<and> fset V \<subseteq> fset V' \<and> svar \<theta> \<subseteq> fset V' \<and>
     svar \<theta> \<subseteq> X \<union> (fset V' - fset V)"

definition infer_res :: "(tvar + evar) fset \<Rightarrow> envty \<Rightarrow> ty \<Rightarrow> (tvar + evar) fset \<Rightarrow> subst \<Rightarrow>
    (tvar + evar) fset \<Rightarrow> bool" where
  "infer_res As E A V \<theta> V' \<longleftrightarrow> res_on ((ftv_env E - fset As) \<union> ftv A) V \<theta> V'"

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
  shows "\<forall>v \<in> fset As. v \<notin> svar \<theta>"
proof
  fix v
  assume v: "v \<in> fset As"
  have "svar \<theta> \<subseteq> (ftv_env E - fset As) \<union> ftv A \<union> (fset V' - fset V)"
    using res by (simp add: infer_res_def res_on_def)
  moreover have "v \<in> fset V" and "v \<notin> ftv A" using inv v by (auto simp: infer_inv_def)
  ultimately show "v \<notin> svar \<theta>" using v by blast
qed

lemma res_on_As:
  assumes "res_on X V \<theta> V'" and "fset As \<subseteq> fset V" and "\<forall>v \<in> fset As. v \<notin> X"
  shows "\<forall>v \<in> fset As. v \<notin> svar \<theta>"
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

text \<open>The context \<open>{x : A}E'\<close> of the case \<open>\<lambda>x.M'\<close> satisfies the condition of Definition 17 if the
  given one does and the quantified variables do not occur in \<open>A\<close>.\<close>

lemma tail_only_ext_drop:
  assumes "tail_only (sforall_set As E)" and "\<forall>v \<in> fset As. v \<notin> ftv A"
  shows "tail_only (sforall_set As (\<lbrace>x : A\<rbrace> env_drop x E))"
proof -
  have "erow (\<lbrace>x : A\<rbrace> env_drop x E) = erow E" by (cases E) simp
  moreover have "elookup (\<lbrace>x : A\<rbrace> env_drop x E) y = (if y = x then Some A else elookup E y)" for y
    by (cases E) simp
  ultimately show ?thesis using assms by (auto simp: tail_only_sforall_set)
qed

subsection \<open>The invariants of the cases of Definition 25\<close>

text \<open>For each case, the assumptions of Definition 25 hold for the recursive calls, the
  assumptions of Theorem 3 for the calls of unify, and Lemma 9 for the output if it holds for
  the outputs of the calls.  The cases \<open>x\<close> and \<open>id\<close>:\<close>

lemma Var_unify_inv:
  assumes inv: "infer_inv As E A V" and h: "fresh_ren As V h"
    and \<rho>: "Inr \<rho> |\<notin>| V |\<union>| h |`| As" and px: "pvar \<rho> = {|x|}"
  defines "E' \<equiv> esubst (rsubst As h) E"
    and "V\<^sub>0 \<equiv> finsert (Inr \<rho>) (V |\<union>| h |`| As)"
  shows "valid_ty (TEnv E')" and "valid_ty (TEnv (\<lbrace>x : A\<rbrace> Env fmempty \<rho>))"
    and "ftv (TEnv E') \<union> ftv (TEnv (\<lbrace>x : A\<rbrace> Env fmempty \<rho>)) \<subseteq> fset V\<^sub>0"
    and "res_on (ftv (TEnv E') \<union> ftv (TEnv (\<lbrace>x : A\<rbrace> Env fmempty \<rho>))) V\<^sub>0 \<theta> V' \<Longrightarrow> infer_res As E A V \<theta> V'"
proof -
  have vE: "valid_env E" and vA: "valid_ty A" and EV: "ftv_env E \<subseteq> fset V" and AV: "ftv A \<subseteq> fset V"
    using inv by (simp_all add: infer_inv_def)
  have ok: "\<forall>v \<in> fset As. gen_name_ok v (h v)" and hV: "\<forall>v \<in> fset As. h v |\<notin>| V"
    using h by (simp_all add: fresh_ren_def)
  show "valid_ty (TEnv E')" unfolding E'_def using vE by (simp add: valid_esubst valid_rsubst[OF ok])
  show "valid_ty (TEnv (\<lbrace>x : A\<rbrace> Env fmempty \<rho>))" using vA px by (simp add: valid_single_env)
  have E': "ftv_env E' \<subseteq> (ftv_env E - fset As) \<union> h ` fset As"
    unfolding E'_def by (rule ftv_rsubst(2)[OF ok])
  have hV0: "h ` fset As \<subseteq> fset V\<^sub>0 - fset V" using hV by (auto simp: V\<^sub>0_def)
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
        ((ftv_env E - fset As) \<union> ftv A) \<union> (fset V\<^sub>0 - fset V)"
      using E' hV0 \<rho>V0 by (auto simp: ftvx)
    with r VV0 show ?thesis unfolding infer_res_def by (rule res_on_weaken)
  qed
qed

lemma Id_unify_inv:
  assumes inv: "infer_inv As E A V" and h: "fresh_ren As V h"
  defines "E' \<equiv> esubst (rsubst As h) E"
    and "V\<^sub>0 \<equiv> V |\<union>| h |`| As"
  shows "valid_ty (TEnv E')" and "valid_ty A" and "ftv (TEnv E') \<union> ftv A \<subseteq> fset V\<^sub>0"
    and "res_on (ftv (TEnv E') \<union> ftv A) V\<^sub>0 \<theta> V' \<Longrightarrow> infer_res As E A V \<theta> V'"
proof -
  have vE: "valid_env E" and vA: "valid_ty A" and EV: "ftv_env E \<subseteq> fset V" and AV: "ftv A \<subseteq> fset V"
    using inv by (simp_all add: infer_inv_def)
  have ok: "\<forall>v \<in> fset As. gen_name_ok v (h v)" and hV: "\<forall>v \<in> fset As. h v |\<notin>| V"
    using h by (simp_all add: fresh_ren_def)
  show "valid_ty (TEnv E')" unfolding E'_def using vE by (simp add: valid_esubst valid_rsubst[OF ok])
  show "valid_ty A" by (rule vA)
  have E': "ftv_env E' \<subseteq> (ftv_env E - fset As) \<union> h ` fset As"
    unfolding E'_def by (rule ftv_rsubst(2)[OF ok])
  have hV0: "h ` fset As \<subseteq> fset V\<^sub>0 - fset V" using hV by (auto simp: V\<^sub>0_def)
  have VV0: "fset V \<subseteq> fset V\<^sub>0" by (auto simp: V\<^sub>0_def)
  have E'V0: "ftv_env E' \<subseteq> fset V\<^sub>0" using E' hV0 VV0 EV by blast
  show "ftv (TEnv E') \<union> ftv A \<subseteq> fset V\<^sub>0" using E'V0 VV0 AV by auto
  show "infer_res As E A V \<theta> V'" if r: "res_on (ftv (TEnv E') \<union> ftv A) V\<^sub>0 \<theta> V'"
  proof -
    have "ftv (TEnv E') \<union> ftv A \<subseteq> ((ftv_env E - fset As) \<union> ftv A) \<union> (fset V\<^sub>0 - fset V)"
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
  have vE: "valid_env E" and vB: "valid_ty B" and AsV: "fset As \<subseteq> fset V"
    and EV: "ftv_env E \<subseteq> fset V" and BV: "ftv B \<subseteq> fset V" and AsB: "\<forall>v \<in> fset As. v \<notin> ftv B"
    and to: "tail_only (sforall_set As E)"
    using inv by (simp_all add: infer_inv_def)
  have \<alpha>As: "Inl \<alpha> \<notin> fset As" using \<alpha> AsV by auto
  show inv1: "infer_inv As E (TVar \<alpha> \<rightarrow> B) (finsert (Inl \<alpha>) V)"
    using vE vB AsV EV BV AsB \<alpha>As to by (auto simp: infer_inv_def)
  let ?X = "(ftv_env E - fset As) \<union> ftv B"
  have weak: "res_on ?X V \<theta>\<^sub>1 V\<^sub>1" if r1: "infer_res As E (TVar \<alpha> \<rightarrow> B) (finsert (Inl \<alpha>) V) \<theta>\<^sub>1 V\<^sub>1"
    using r1[unfolded infer_res_def] by (rule res_on_weaken) (use \<alpha> \<alpha>As in auto)
  show inv2: "infer_inv As (esubst \<theta>\<^sub>1 E) (fst \<theta>\<^sub>1 \<alpha>) V\<^sub>1"
    if r1: "infer_res As E (TVar \<alpha> \<rightarrow> B) (finsert (Inl \<alpha>) V) \<theta>\<^sub>1 V\<^sub>1"
  proof -
    have r: "res_on ?X V \<theta>\<^sub>1 V\<^sub>1" using r1 by (rule weak)
    have v1: "valid_subst \<theta>\<^sub>1" and VV1: "fset V \<subseteq> fset V\<^sub>1" and s1: "svar \<theta>\<^sub>1 \<subseteq> fset V\<^sub>1"
      and s1X: "svar \<theta>\<^sub>1 \<subseteq> ?X \<union> (fset V\<^sub>1 - fset V)"
      using r by (simp_all add: res_on_def)
    have \<alpha>V1: "Inl \<alpha> \<in> fset V\<^sub>1"
      using r1 by (auto simp: infer_res_def res_on_def)
    have As1: "\<forall>v \<in> fset As. v \<notin> svar \<theta>\<^sub>1" using s1X AsV AsB by blast
    have f\<alpha>: "ftv (fst \<theta>\<^sub>1 \<alpha>) \<subseteq> insert (Inl \<alpha>) (svar \<theta>\<^sub>1)" by (rule ftv_fst_svar)
    have fE: "ftv_env (esubst \<theta>\<^sub>1 E) \<subseteq> ftv_env E \<union> svar \<theta>\<^sub>1" by (rule ftv_esubst_svar)
    have "valid_env (esubst \<theta>\<^sub>1 E)" using v1 vE by (rule valid_esubst)
    moreover have "valid_ty (fst \<theta>\<^sub>1 \<alpha>)" using v1 by (rule valid_substD(1))
    moreover have "fset As \<subseteq> fset V\<^sub>1" using AsV VV1 by blast
    moreover have "ftv_env (esubst \<theta>\<^sub>1 E) \<subseteq> fset V\<^sub>1" using fE EV VV1 s1 by blast
    moreover have "ftv (fst \<theta>\<^sub>1 \<alpha>) \<subseteq> fset V\<^sub>1" using f\<alpha> s1 \<alpha>V1 by blast
    moreover have "\<forall>v \<in> fset As. v \<notin> ftv (fst \<theta>\<^sub>1 \<alpha>)" using f\<alpha> As1 \<alpha>As by auto
    moreover have "tail_only (sforall_set As (esubst \<theta>\<^sub>1 E))"
      using to As1 by (rule tail_only_sforall_set_esubst)
    ultimately show ?thesis by (simp add: infer_inv_def)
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
    ultimately have "(ftv_env (esubst \<theta>\<^sub>1 E) - fset As) \<union> ftv (fst \<theta>\<^sub>1 \<alpha>) \<subseteq> ?X \<union> (fset V\<^sub>1 - fset V)"
      using s1X \<alpha>V1 by blast
    with r r2[unfolded infer_res_def] show ?thesis unfolding infer_res_def by (rule res_on_comp)
  qed
qed

text \<open>The case \<open>\<lambda>x.M\<close> when \<open>E\<^sub>0\<close> binds \<open>x\<close>; the case of a tail that is not quantified is reduced to
  this one with \<open>E\<^sub>0 = E[\<rho>' := {x : \<gamma>}\<rho>]\<close> below.\<close>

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
  have vE: "valid_env E\<^sub>0" and vC: "valid_ty C" and AsV: "fset As \<subseteq> fset V"
    and EV: "ftv_env E\<^sub>0 \<subseteq> fset V" and CV: "ftv C \<subseteq> fset V" and AsC: "\<forall>v \<in> fset As. v \<notin> ftv C"
    and to: "tail_only (sforall_set As E\<^sub>0)"
    using inv by (simp_all add: infer_inv_def)
  have \<alpha>As: "Inl \<alpha> \<notin> fset As" and \<beta>As: "Inl \<beta> \<notin> fset As" using \<alpha> \<beta> AsV by auto
  have "x |\<in>| edom E\<^sub>0" using x by (cases E\<^sub>0) (auto intro: fmdomI)
  with vE have xp: "x |\<in>| pvar (erow E\<^sub>0)" by (rule edom_pvar)
  have ftvE': "ftv_env (\<lbrace>x : TVar \<alpha>\<rbrace> env_drop x E\<^sub>0) \<subseteq> insert (Inl \<alpha>) (ftv_env E\<^sub>0)"
    using ftv_ext_drop[of x "TVar \<alpha>" E\<^sub>0] by simp
  have to': "tail_only (sforall_set As (\<lbrace>x : TVar \<alpha>\<rbrace> env_drop x E\<^sub>0))"
    using to by (rule tail_only_ext_drop) (use \<alpha>As in auto)
  show "infer_inv As (\<lbrace>x : TVar \<alpha>\<rbrace> env_drop x E\<^sub>0) (TVar \<beta>) (finsert (Inl \<alpha>) (finsert (Inl \<beta>) V))"
    using vE xp AsV EV ftvE' \<beta>As to' by (auto simp: infer_inv_def valid_ext_drop)
  let ?V' = "finsert (Inl \<alpha>) (finsert (Inl \<beta>) V)"
  let ?X = "(ftv_env E\<^sub>0 - fset As) \<union> ftv C"
  have weak: "res_on ?X V \<theta>\<^sub>1 V\<^sub>1" and \<alpha>\<beta>V1: "Inl \<alpha> \<in> fset V\<^sub>1 - fset V" "Inl \<beta> \<in> fset V\<^sub>1 - fset V"
    if r1: "infer_res As (\<lbrace>x : TVar \<alpha>\<rbrace> env_drop x E\<^sub>0) (TVar \<beta>) ?V' \<theta>\<^sub>1 V\<^sub>1"
  proof -
    have sub: "(ftv_env (\<lbrace>x : TVar \<alpha>\<rbrace> env_drop x E\<^sub>0) - fset As) \<union> ftv (TVar \<beta>) \<subseteq>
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

text \<open>The substitution \<open>[\<rho>' := {x : \<gamma>}\<rho>]\<close> of the case \<open>\<lambda>x.M\<close> when \<open>E\<close> has no \<open>x\<close>-binding and
  its tail is not quantified.\<close>

lemma LamU_subst:
  assumes inv: "infer_inv As E C V" and x: "x |\<notin>| pvar (erow E)" and nq: "Inr (erow E) \<notin> fset As"
    and \<gamma>: "Inl \<gamma> |\<notin>| V" and \<rho>: "Inr \<rho> |\<notin>| V" and p\<rho>: "pvar \<rho> = finsert x (pvar (erow E))"
  defines "\<sigma> \<equiv> esingle (erow E) (\<lbrace>x : TVar \<gamma>\<rbrace> Env fmempty \<rho>)"
    and "W \<equiv> finsert (Inl \<gamma>) (finsert (Inr \<rho>) V)"
  shows "valid_subst \<sigma>" and "elookup (esubst \<sigma> E) x = Some (TVar \<gamma>)"
    and "infer_inv As (esubst \<sigma> E) (tsubst \<sigma> C) W"
    and "\<forall>v \<in> fset As. v \<notin> svar \<sigma>"
    and "infer_res As (esubst \<sigma> E) (tsubst \<sigma> C) W \<theta> V' \<Longrightarrow> infer_res As E C V (\<sigma> \<circ>\<^sub>s \<theta>) V'"
proof -
  have vE: "valid_env E" and vC: "valid_ty C" and AsV: "fset As \<subseteq> fset V"
    and EV: "ftv_env E \<subseteq> fset V" and CV: "ftv C \<subseteq> fset V" and AsC: "\<forall>v \<in> fset As. v \<notin> ftv C"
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
  have \<gamma>As: "Inl \<gamma> \<notin> fset As" and \<rho>As: "Inr \<rho> \<notin> fset As" using \<gamma> \<rho> AsV by auto
  show As\<sigma>: "\<forall>v \<in> fset As. v \<notin> svar \<sigma>" using s\<sigma> \<gamma>As \<rho>As nq by auto
  have fE: "ftv_env (esubst \<sigma> E) \<subseteq> ftv_env E \<union> svar \<sigma>" by (rule ftv_esubst_svar)
  have fC: "ftv (tsubst \<sigma> C) \<subseteq> ftv C \<union> svar \<sigma>" by (rule ftv_tsubst_svar)
  have row\<sigma>: "erow (esubst \<sigma> E) = \<rho>" by (cases E) (simp add: \<sigma>_def esingle_def)
  have "valid_env (esubst \<sigma> E)" using v\<sigma> vE by (rule valid_esubst)
  moreover have "valid_ty (tsubst \<sigma> C)" using v\<sigma> vC by (rule valid_tsubst)
  moreover have "fset As \<subseteq> fset W" using AsV by (auto simp: W_def)
  moreover have "ftv_env (esubst \<sigma> E) \<subseteq> fset W" using fE s\<sigma> row EV by (auto simp: W_def)
  moreover have "ftv (tsubst \<sigma> C) \<subseteq> fset W" using fC s\<sigma> row EV CV by (auto simp: W_def)
  moreover have "\<forall>v \<in> fset As. v \<notin> ftv (tsubst \<sigma> C)" using fC As\<sigma> AsC by blast
  moreover have "tail_only (sforall_set As (esubst \<sigma> E))"
    using \<rho>As row\<sigma> by (simp add: tail_only_sforall_set)
  ultimately show "infer_inv As (esubst \<sigma> E) (tsubst \<sigma> C) W" by (simp add: infer_inv_def)
  show "infer_res As E C V (\<sigma> \<circ>\<^sub>s \<theta>) V'" if r: "infer_res As (esubst \<sigma> E) (tsubst \<sigma> C) W \<theta> V'"
  proof -
    let ?X = "(ftv_env E - fset As) \<union> ftv C"
    have r\<sigma>: "res_on ?X V \<sigma> W"
      unfolding res_on_def using v\<sigma> s\<sigma> row EV \<gamma> \<rho> nq by (auto simp: W_def)
    have "(ftv_env (esubst \<sigma> E) - fset As) \<union> ftv (tsubst \<sigma> C) \<subseteq> ?X \<union> (fset W - fset V)"
      using fE fC s\<sigma> row \<gamma> \<rho> nq by (auto simp: W_def)
    with r\<sigma> r[unfolded infer_res_def] show ?thesis
      unfolding infer_res_def by (rule res_on_comp)
  qed
qed

text \<open>The case \<open>\<lambda>x.M\<close> when \<open>E\<close> has no \<open>x\<close>-binding and its tail \<open>\<rho>'\<close> is quantified (note H16): the
  body is inferred in \<open>{x\<^sub>1 : A\<^sub>1}\<cdots>{x\<^sub>k : A\<^sub>k}{x : \<alpha>}\<rho>\<close>, with the fresh \<open>\<rho>\<close> in place of \<open>\<rho>'\<close> in the
  quantified set.  The quantified variables are not in \<open>var(\<theta>\<^sub>1)\<close>, and neither is \<open>\<rho>'\<close>, which
  does not occur in the bindings.\<close>

lemma LamQ_inv:
  assumes inv: "infer_inv As E C V" and xn: "elookup E x = None" and q: "Inr (erow E) \<in> fset As"
    and \<alpha>: "Inl \<alpha> |\<notin>| V" and \<beta>: "Inl \<beta> |\<notin>| V" and \<alpha>\<beta>: "\<alpha> \<noteq> \<beta>"
    and \<rho>: "Inr \<rho> |\<notin>| V" and p\<rho>: "pvar \<rho> = finsert x (pvar (erow E))"
  defines "As' \<equiv> finsert (Inr \<rho>) (As |-| {|Inr (erow E)|})"
    and "E' \<equiv> \<lbrace>x : TVar \<alpha>\<rbrace> Env (ebinds E) \<rho>"
    and "W \<equiv> finsert (Inl \<alpha>) (finsert (Inl \<beta>) (finsert (Inr \<rho>) V))"
  shows "infer_inv As' E' (TVar \<beta>) W"
    and "infer_res As' E' (TVar \<beta>) W \<theta>\<^sub>1 V\<^sub>1 \<Longrightarrow> \<forall>v \<in> fset As. v \<notin> svar \<theta>\<^sub>1"
    and "infer_res As' E' (TVar \<beta>) W \<theta>\<^sub>1 V\<^sub>1 \<Longrightarrow>
      valid_ty (tsubst \<theta>\<^sub>1 C) \<and> valid_ty (tsubst \<theta>\<^sub>1 (TVar \<alpha> \<rightarrow> TVar \<beta>)) \<and>
      ftv (tsubst \<theta>\<^sub>1 C) \<union> ftv (tsubst \<theta>\<^sub>1 (TVar \<alpha> \<rightarrow> TVar \<beta>)) \<subseteq> fset V\<^sub>1"
    and "infer_res As' E' (TVar \<beta>) W \<theta>\<^sub>1 V\<^sub>1 \<Longrightarrow>
      res_on (ftv (tsubst \<theta>\<^sub>1 C) \<union> ftv (tsubst \<theta>\<^sub>1 (TVar \<alpha> \<rightarrow> TVar \<beta>))) V\<^sub>1 \<theta>\<^sub>2 V\<^sub>2 \<Longrightarrow>
      infer_res As E C V (\<theta>\<^sub>1 \<circ>\<^sub>s \<theta>\<^sub>2) V\<^sub>2"
proof -
  have vE: "valid_env E" and vC: "valid_ty C" and AsV: "fset As \<subseteq> fset V"
    and EV: "ftv_env E \<subseteq> fset V" and CV: "ftv C \<subseteq> fset V" and AsC: "\<forall>v \<in> fset As. v \<notin> ftv C"
    and to: "tail_only (sforall_set As E)"
    using inv by (simp_all add: infer_inv_def)
  have tl: "Inr (erow E) \<notin> ftv A" if "elookup E y = Some A" for y A
    using to q that by (simp add: tail_only_sforall_set)
  have x\<rho>: "x |\<in>| pvar \<rho>" using p\<rho> by simp
  have xE: "x |\<notin>| edom (Env (ebinds E) \<rho>)" using xn by (simp add: elookup_None_iff)
  have bE: "ftv A \<subseteq> ftv_env E" if "elookup E y = Some A" for y A
    using that by (rule ftv_elookup_subset)
  have fE0: "ftv_env (Env (ebinds E) \<rho>) = insert (Inr \<rho>) {v. \<exists>y A. elookup E y = Some A \<and> v \<in> ftv A}"
  proof (rule set_eqI)
    fix v
    show "v \<in> ftv_env (Env (ebinds E) \<rho>) \<longleftrightarrow> v \<in> insert (Inr \<rho>) {v. \<exists>y A. elookup E y = Some A \<and> v \<in> ftv A}"
      by (simp only: ftv_env_iff fmlookup_ebinds) blast
  qed
  have fE': "ftv_env E' = insert (Inl \<alpha>) (insert (Inr \<rho>) {v. \<exists>y A. elookup E y = Some A \<and> v \<in> ftv A})"
    unfolding E'_def ftv_env_ext[OF xE] fE0 by auto
  have \<rho>E: "Inr \<rho> \<notin> ftv_env E" and \<alpha>E: "Inl \<alpha> \<notin> ftv_env E" using \<rho> \<alpha> EV by auto
  have \<rho>As: "Inr \<rho> \<notin> fset As" and \<alpha>As: "Inl \<alpha> \<notin> fset As" and \<beta>As: "Inl \<beta> \<notin> fset As"
    using \<rho> \<alpha> \<beta> AsV by auto
  have As': "fset As' = insert (Inr \<rho>) (fset As - {Inr (erow E)})" by (simp add: As'_def)
  have vE': "valid_env E'"
  proof -
    have "valid_env (Env (ebinds E) \<rho>)"
      using vE p\<rho> by (cases E) (auto simp: fsubset_iff)
    then show ?thesis unfolding E'_def using x\<rho> by (simp add: valid_env_ext[OF xE])
  qed
  have to': "tail_only (sforall_set As' E')"
  proof -
    have "erow E' = \<rho>" by (simp add: E'_def)
    moreover have "Inr \<rho> \<notin> ftv A" if "elookup E' y = Some A" for y A
    proof (cases "y = x")
      case True
      with that show ?thesis by (auto simp: E'_def)
    next
      case False
      with that have "elookup E y = Some A" by (simp add: E'_def)
      with bE \<rho>E show ?thesis by blast
    qed
    ultimately show ?thesis by (simp add: tail_only_sforall_set)
  qed
  show inv': "infer_inv As' E' (TVar \<beta>) W"
    unfolding infer_inv_def
  proof (intro conjI)
    show "valid_env E'" by (rule vE')
    show "valid_ty (TVar \<beta>)" by simp
    show "fset As' \<subseteq> fset W" using AsV by (auto simp: As' W_def)
    show "ftv_env E' \<subseteq> fset W" using bE EV by (auto simp: fE' W_def)
    show "ftv (TVar \<beta>) \<subseteq> fset W" by (simp add: W_def)
    show "\<forall>v \<in> fset As'. v \<notin> ftv (TVar \<beta>)" using \<beta>As by (auto simp: As')
    show "tail_only (sforall_set As' E')" by (rule to')
  qed
  let ?X = "(ftv_env E - fset As) \<union> ftv C"
  let ?X' = "(ftv_env E' - fset As') \<union> ftv (TVar \<beta>)"
  have X'X: "?X' \<subseteq> ?X \<union> (fset W - fset V)"
  proof
    fix v
    assume v: "v \<in> ?X'"
    show "v \<in> ?X \<union> (fset W - fset V)"
    proof (cases "v = Inl \<alpha> \<or> v = Inl \<beta> \<or> v = Inr \<rho>")
      case True
      then show ?thesis using \<alpha> \<beta> \<rho> by (auto simp: W_def)
    next
      case False
      with v obtain y A where yA: "elookup E y = Some A" and vA: "v \<in> ftv A" and vAs': "v \<notin> fset As'"
        by (auto simp: fE')
      have "v \<noteq> Inr (erow E)" using tl[OF yA] vA by blast
      then have "v \<notin> fset As" using vAs' False by (auto simp: As')
      with bE[OF yA] vA show ?thesis by blast
    qed
  qed
  have weak: "res_on ?X V \<theta>\<^sub>1 V\<^sub>1" and \<alpha>\<beta>V1: "Inl \<alpha> \<in> fset V\<^sub>1 - fset V" "Inl \<beta> \<in> fset V\<^sub>1 - fset V"
    and s1X': "svar \<theta>\<^sub>1 \<subseteq> ?X' \<union> (fset V\<^sub>1 - fset W)" and WV1: "fset W \<subseteq> fset V\<^sub>1"
    if r1: "infer_res As' E' (TVar \<beta>) W \<theta>\<^sub>1 V\<^sub>1"
  proof -
    have r1': "res_on ?X' W \<theta>\<^sub>1 V\<^sub>1" using r1 by (simp add: infer_res_def)
    show "res_on ?X V \<theta>\<^sub>1 V\<^sub>1" by (rule res_on_weaken[OF r1' _ X'X]) (auto simp: W_def)
    show "Inl \<alpha> \<in> fset V\<^sub>1 - fset V" "Inl \<beta> \<in> fset V\<^sub>1 - fset V"
      using r1' \<alpha> \<beta> by (auto simp: res_on_def W_def)
    show "svar \<theta>\<^sub>1 \<subseteq> ?X' \<union> (fset V\<^sub>1 - fset W)" and "fset W \<subseteq> fset V\<^sub>1"
      using r1' by (simp_all add: res_on_def)
  qed
  show "\<forall>v \<in> fset As. v \<notin> svar \<theta>\<^sub>1" if r1: "infer_res As' E' (TVar \<beta>) W \<theta>\<^sub>1 V\<^sub>1"
  proof
    fix v
    assume vAs: "v \<in> fset As"
    have vW: "v \<in> fset W" using vAs AsV by (auto simp: W_def)
    have "v \<notin> ?X'"
    proof
      assume "v \<in> ?X'"
      then consider "v \<in> ftv_env E'" "v \<notin> fset As'" | "v = Inl \<beta>" by auto
      then show False
      proof cases
        case 1
        then have "v \<noteq> Inr \<rho>" by (auto simp: As')
        with 1 vAs have "v = Inr (erow E)" by (auto simp: As')
        moreover from 1 have "v \<noteq> Inl \<alpha>" using vAs \<alpha>As by blast
        ultimately obtain y A where "elookup E y = Some A" "Inr (erow E) \<in> ftv A"
          using 1 \<open>v \<noteq> Inr \<rho>\<close> by (auto simp: fE')
        with tl show False by blast
      next
        case 2
        with vAs \<beta>As show False by simp
      qed
    qed
    with s1X'[OF r1] vW show "v \<notin> svar \<theta>\<^sub>1" by blast
  qed
  show "valid_ty (tsubst \<theta>\<^sub>1 C) \<and> valid_ty (tsubst \<theta>\<^sub>1 (TVar \<alpha> \<rightarrow> TVar \<beta>)) \<and>
      ftv (tsubst \<theta>\<^sub>1 C) \<union> ftv (tsubst \<theta>\<^sub>1 (TVar \<alpha> \<rightarrow> TVar \<beta>)) \<subseteq> fset V\<^sub>1"
    if r1: "infer_res As' E' (TVar \<beta>) W \<theta>\<^sub>1 V\<^sub>1"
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
  show "infer_res As E C V (\<theta>\<^sub>1 \<circ>\<^sub>s \<theta>\<^sub>2) V\<^sub>2"
    if r1: "infer_res As' E' (TVar \<beta>) W \<theta>\<^sub>1 V\<^sub>1"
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

text \<open>The case \<open>M \<circ> N\<close>.  The quantified set of the second call consists of variables that do not
  occur in \<open>B\<theta>\<^sub>1\<close>, and the context of the second call satisfies the condition of Definition 17,
  since it is a closure.\<close>

lemma Comp_inv:
  assumes inv: "infer_inv As E B V" and \<rho>: "Inr \<rho> |\<notin>| V" and p\<rho>: "pvar \<rho> = {||}"
  shows "infer_inv As E (TEnv (Env fmempty \<rho>)) (finsert (Inr \<rho>) V)"
    and "infer_res As E (TEnv (Env fmempty \<rho>)) (finsert (Inr \<rho>) V) \<theta>\<^sub>1 V\<^sub>1 \<Longrightarrow>
      infer_inv (comp_qvars As E \<theta>\<^sub>1 \<rho>) (snd \<theta>\<^sub>1 \<rho>) (tsubst \<theta>\<^sub>1 B) V\<^sub>1"
    and "infer_res As E (TEnv (Env fmempty \<rho>)) (finsert (Inr \<rho>) V) \<theta>\<^sub>1 V\<^sub>1 \<Longrightarrow>
      infer_res (comp_qvars As E \<theta>\<^sub>1 \<rho>) (snd \<theta>\<^sub>1 \<rho>) (tsubst \<theta>\<^sub>1 B) V\<^sub>1 \<theta>\<^sub>2 V\<^sub>2 \<Longrightarrow>
      infer_res As E B V (\<theta>\<^sub>1 \<circ>\<^sub>s \<theta>\<^sub>2) V\<^sub>2"
proof -
  have vE: "valid_env E" and vB: "valid_ty B" and AsV: "fset As \<subseteq> fset V"
    and EV: "ftv_env E \<subseteq> fset V" and BV: "ftv B \<subseteq> fset V" and AsB: "\<forall>v \<in> fset As. v \<notin> ftv B"
    and to: "tail_only (sforall_set As E)"
    using inv by (simp_all add: infer_inv_def)
  have \<rho>As: "Inr \<rho> \<notin> fset As" using \<rho> AsV by auto
  show "infer_inv As E (TEnv (Env fmempty \<rho>)) (finsert (Inr \<rho>) V)"
    using vE AsV EV p\<rho> \<rho>As to by (auto simp: infer_inv_def)
  let ?X = "(ftv_env E - fset As) \<union> ftv B"
  let ?X1 = "(ftv_env E - fset As) \<union> ftv (TEnv (Env fmempty \<rho>))"
  let ?F = "ftv_env (esubst \<theta>\<^sub>1 E) - fset As"
  let ?Q = "clos_vars (snd \<theta>\<^sub>1 \<rho>) ?F"
  have facts: "valid_subst \<theta>\<^sub>1" "fset V \<subseteq> fset V\<^sub>1" "Inr \<rho> \<in> fset V\<^sub>1 - fset V" "svar \<theta>\<^sub>1 \<subseteq> fset V\<^sub>1"
    "svar \<theta>\<^sub>1 \<subseteq> (ftv_env E - fset As) \<union> {Inr \<rho>} \<union> (fset V\<^sub>1 - fset (finsert (Inr \<rho>) V))"
    "res_on ?X V \<theta>\<^sub>1 V\<^sub>1"
    if r1: "infer_res As E (TEnv (Env fmempty \<rho>)) (finsert (Inr \<rho>) V) \<theta>\<^sub>1 V\<^sub>1"
  proof -
    have r: "res_on ?X1 (finsert (Inr \<rho>) V) \<theta>\<^sub>1 V\<^sub>1" using r1 by (simp add: infer_res_def)
    then show "valid_subst \<theta>\<^sub>1" "fset V \<subseteq> fset V\<^sub>1" "Inr \<rho> \<in> fset V\<^sub>1 - fset V" "svar \<theta>\<^sub>1 \<subseteq> fset V\<^sub>1"
      "svar \<theta>\<^sub>1 \<subseteq> (ftv_env E - fset As) \<union> {Inr \<rho>} \<union> (fset V\<^sub>1 - fset (finsert (Inr \<rho>) V))"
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
      and s1X: "svar \<theta>\<^sub>1 \<subseteq> (ftv_env E - fset As) \<union> {Inr \<rho>} \<union> (fset V\<^sub>1 - fset (finsert (Inr \<rho>) V))"
      using f by simp_all
    have As1: "\<forall>v \<in> fset As. v \<notin> svar \<theta>\<^sub>1" using s1X AsV \<rho>As by auto
    have f\<rho>: "ftv_env (snd \<theta>\<^sub>1 \<rho>) \<subseteq> insert (Inr \<rho>) (svar \<theta>\<^sub>1)" by (rule ftv_snd_svar)
    have fB: "ftv (tsubst \<theta>\<^sub>1 B) \<subseteq> ftv B \<union> svar \<theta>\<^sub>1" by (rule ftv_tsubst_svar)
    have Q\<rho>: "w \<in> ftv_env (snd \<theta>\<^sub>1 \<rho>)" if "w \<in> ?Q" for w using that by (rule clos_vars_ftv)
    have noB: "w \<notin> ftv (tsubst \<theta>\<^sub>1 B)" if wQ: "w \<in> ?Q" for w
    proof
      assume wB: "w \<in> ftv (tsubst \<theta>\<^sub>1 B)"
      have wF: "w \<notin> ?F" using wQ by (simp add: clos_vars_def)
      have w\<rho>: "w \<in> ftv_env (snd \<theta>\<^sub>1 \<rho>)" using wQ by (rule Q\<rho>)
      from wB obtain v where v: "v \<in> ftv B" and wv: "w \<in> ftv (vimg \<theta>\<^sub>1 v)"
        using ftv_tsubst by blast
      have vV: "v \<in> fset V" using v BV by blast
      show False
      proof (cases "v \<in> sdom \<theta>\<^sub>1")
        case vdom: True
        then have "v \<in> svar \<theta>\<^sub>1" using sdom_subset_svar by blast
        with s1X vV \<rho> have vfE: "v \<in> ftv_env E" by auto
        have "ftv (vimg \<theta>\<^sub>1 v) \<subseteq> ftv_env (esubst \<theta>\<^sub>1 E)" using v1 vE vfE by (rule ftv_vimg_esubst)
        with wv have wE: "w \<in> ftv_env (esubst \<theta>\<^sub>1 E)" by blast
        show False
        proof (cases "w \<in> fset As")
          case True
          have "ftv (vimg \<theta>\<^sub>1 v) \<subseteq> svar \<theta>\<^sub>1" using vdom by (rule ftv_vimg_subset_svar)
          with wv As1 True show False by blast
        next
          case False
          with wE wF show False by simp
        qed
      next
        case vdom: False
        then have "vimg \<theta>\<^sub>1 v = var_ty v" by (simp add: in_sdom_vimg)
        with wv have vw: "v = w" by simp
        show False
        proof (cases "w \<in> fset As")
          case True
          with v vw AsB show False by auto
        next
          case wAs: False
          have \<rho>dom: "Inr \<rho> \<in> sdom \<theta>\<^sub>1"
          proof (rule ccontr)
            assume "Inr \<rho> \<notin> sdom \<theta>\<^sub>1"
            then have "vimg \<theta>\<^sub>1 (Inr \<rho>) = var_ty (Inr \<rho>)" by (simp add: in_sdom_vimg)
            then have "snd \<theta>\<^sub>1 \<rho> = Env fmempty \<rho>" by simp
            with w\<rho> have "w = Inr \<rho>" by simp
            with vw vV \<rho> show False by simp
          qed
          then have "ftv (vimg \<theta>\<^sub>1 (Inr \<rho>)) \<subseteq> svar \<theta>\<^sub>1" by (rule ftv_vimg_subset_svar)
          with w\<rho> have "w \<in> svar \<theta>\<^sub>1" by auto
          with s1X vV vw \<rho> have wE0: "w \<in> ftv_env E" by auto
          have "ftv (vimg \<theta>\<^sub>1 w) \<subseteq> ftv_env (esubst \<theta>\<^sub>1 E)" using v1 vE wE0 by (rule ftv_vimg_esubst)
          moreover have "vimg \<theta>\<^sub>1 w = var_ty w" using vdom vw by (simp add: in_sdom_vimg)
          ultimately have "w \<in> ftv_env (esubst \<theta>\<^sub>1 E)" by simp
          with wAs wF show False by simp
        qed
      qed
    qed
    have "valid_env (snd \<theta>\<^sub>1 \<rho>)" using v1 by (rule valid_substD(2))
    moreover have "valid_ty (tsubst \<theta>\<^sub>1 B)" using v1 vB by (rule valid_tsubst)
    moreover have "?Q \<subseteq> fset V\<^sub>1" using Q\<rho> f\<rho> s1 \<rho>V1 by blast
    moreover have "ftv_env (snd \<theta>\<^sub>1 \<rho>) \<subseteq> fset V\<^sub>1" using f\<rho> s1 \<rho>V1 by blast
    moreover have "ftv (tsubst \<theta>\<^sub>1 B) \<subseteq> fset V\<^sub>1" using fB BV VV1 s1 by blast
    moreover have "\<forall>w \<in> ?Q. w \<notin> ftv (tsubst \<theta>\<^sub>1 B)" using noB by blast
    moreover have "tail_only (sforall_set (comp_qvars As E \<theta>\<^sub>1 \<rho>) (snd \<theta>\<^sub>1 \<rho>))"
      using tail_only_closure[of "snd \<theta>\<^sub>1 \<rho>" ?F] by (simp add: closure_sforall_set comp_qvars_def)
    ultimately show ?thesis by (simp add: infer_inv_def fset_comp_qvars)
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
    have "(ftv_env (snd \<theta>\<^sub>1 \<rho>) - fset (comp_qvars As E \<theta>\<^sub>1 \<rho>)) \<union> ftv (tsubst \<theta>\<^sub>1 B) \<subseteq>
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
  have vE: "valid_env E" and vA: "valid_ty A" and AsV: "fset As \<subseteq> fset V"
    and EV: "ftv_env E \<subseteq> fset V" and AV: "ftv A \<subseteq> fset V" and AsA: "\<forall>v \<in> fset As. v \<notin> ftv A"
    and to: "tail_only (sforall_set As E)"
    using inv by (simp_all add: infer_inv_def)
  have \<alpha>As: "Inl \<alpha> \<notin> fset As" and \<gamma>As: "Inl \<gamma> \<notin> fset As" and \<rho>As: "Inr \<rho> \<notin> fset As"
    using \<alpha> \<gamma> \<rho> AsV by auto
  let ?V0 = "finsert (Inl \<alpha>) (finsert (Inl \<gamma>) (finsert (Inr \<rho>) V))"
  let ?X = "(ftv_env E - fset As) \<union> ftv A"
  let ?G = "TEnv (\<lbrace>x : TVar \<gamma>\<rbrace> Env fmempty \<rho>)"
  have fG: "ftv ?G = {Inr \<rho>, Inl \<gamma>}" by (simp add: ftv_single_env)
  show "infer_inv As E (TVar \<alpha>) ?V0" using vE AsV EV \<alpha>As to by (auto simp: infer_inv_def)
  have facts1: "res_on ?X V \<theta>\<^sub>1 V\<^sub>1" "fset ?V0 \<subseteq> fset V\<^sub>1"
    if r1: "infer_res As E (TVar \<alpha>) ?V0 \<theta>\<^sub>1 V\<^sub>1"
  proof -
    have r: "res_on ((ftv_env E - fset As) \<union> ftv (TVar \<alpha>)) ?V0 \<theta>\<^sub>1 V\<^sub>1"
      using r1 by (simp add: infer_res_def)
    have sub: "(ftv_env E - fset As) \<union> ftv (TVar \<alpha>) \<subseteq> ?X \<union> (fset ?V0 - fset V)"
      using \<alpha> by auto
    show "res_on ?X V \<theta>\<^sub>1 V\<^sub>1" by (rule res_on_weaken[OF r _ sub]) auto
    show "fset ?V0 \<subseteq> fset V\<^sub>1" using r by (simp add: res_on_def)
  qed
  have As1: "\<forall>v \<in> fset As. v \<notin> svar \<theta>\<^sub>1" if r1: "infer_res As E (TVar \<alpha>) ?V0 \<theta>\<^sub>1 V\<^sub>1"
  proof -
    have "svar \<theta>\<^sub>1 \<subseteq> ?X \<union> (fset V\<^sub>1 - fset V)" using facts1(1)[OF r1] by (simp add: res_on_def)
    then show ?thesis using AsV AsA by blast
  qed
  have inv2: "infer_inv As (esubst \<theta>\<^sub>1 E) ?G V\<^sub>1" if r1: "infer_res As E (TVar \<alpha>) ?V0 \<theta>\<^sub>1 V\<^sub>1"
  proof -
    note f = facts1[OF r1]
    have v1: "valid_subst \<theta>\<^sub>1" and s1: "svar \<theta>\<^sub>1 \<subseteq> fset V\<^sub>1" and VV1: "fset V \<subseteq> fset V\<^sub>1"
      using f(1) by (simp_all add: res_on_def)
    have fE: "ftv_env (esubst \<theta>\<^sub>1 E) \<subseteq> ftv_env E \<union> svar \<theta>\<^sub>1" by (rule ftv_esubst_svar)
    have "valid_env (esubst \<theta>\<^sub>1 E)" using v1 vE by (rule valid_esubst)
    moreover have "valid_ty ?G" using px by (simp add: valid_single_env)
    moreover have "fset As \<subseteq> fset V\<^sub>1" using AsV VV1 by blast
    moreover have "ftv_env (esubst \<theta>\<^sub>1 E) \<subseteq> fset V\<^sub>1" using fE EV VV1 s1 by blast
    moreover have "ftv ?G \<subseteq> fset V\<^sub>1" using f(2) by (auto simp: fG)
    moreover have "\<forall>v \<in> fset As. v \<notin> ftv ?G" using \<gamma>As \<rho>As by (auto simp: fG)
    moreover have "tail_only (sforall_set As (esubst \<theta>\<^sub>1 E))"
      using to As1[OF r1] by (rule tail_only_sforall_set_esubst)
    ultimately show ?thesis by (simp add: infer_inv_def)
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
    have r2': "res_on ((ftv_env (esubst \<theta>\<^sub>1 E) - fset As) \<union> ftv ?G) V\<^sub>1 \<theta>\<^sub>2 V\<^sub>2"
      using r2 by (simp add: infer_res_def)
    have fE: "ftv_env (esubst \<theta>\<^sub>1 E) \<subseteq> ftv_env E \<union> svar \<theta>\<^sub>1" by (rule ftv_esubst_svar)
    have sub: "(ftv_env (esubst \<theta>\<^sub>1 E) - fset As) \<union> ftv ?G \<subseteq> ?X \<union> (fset V\<^sub>1 - fset V)"
      using fE s1X f(2) \<gamma> \<rho> by (auto simp: fG)
    show "svar \<theta>\<^sub>1 \<subseteq> ?X \<union> (fset V\<^sub>1 - fset V)" by (rule s1X)
    have s2: "svar \<theta>\<^sub>2 \<subseteq> ((ftv_env (esubst \<theta>\<^sub>1 E) - fset As) \<union> ftv ?G) \<union> (fset V\<^sub>2 - fset V\<^sub>1)"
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

text \<open>Lemma 9 (note H19) is proved by induction on the derivation of \<open>infer\<close>, with the lemmas
  above for the cases.  The quantified set may contain environment type variables, and \<open>\<theta>\<close>
  touches none of them.\<close>

lemma infer_res_Some:
  "infer As E M A V r \<Longrightarrow> infer_inv As E A V \<Longrightarrow> r = Some (\<theta>, V') \<Longrightarrow> infer_res As E A V \<theta> V'"
proof (induction arbitrary: \<theta> V' rule: infer.induct)
  case (Var As V h \<rho> x E A r)
  note I = Var_unify_inv[OF Var.prems(1) Var.hyps(1-3)]
  have "unify (TEnv (esubst (rsubst As h) E)) (TEnv (\<lbrace>x : A\<rbrace> Env fmempty \<rho>))
      (finsert (Inr \<rho>) (V |\<union>| h |`| As)) (Some (\<theta>, V'))"
    using Var.hyps(4) Var.prems(2) by simp
  then have "res_on (ftv (TEnv (esubst (rsubst As h) E)) \<union>
      ftv (TEnv (\<lbrace>x : A\<rbrace> Env fmempty \<rho>))) (finsert (Inr \<rho>) (V |\<union>| h |`| As)) \<theta> V'"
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
  case (LamU E x As \<alpha> V \<beta> \<gamma> \<rho> \<sigma> M \<theta>\<^sub>1 V\<^sub>1 C r)
  have nq: "Inr (erow E) \<notin> fset As" using LamU.hyps(3) by simp
  note S = LamU_subst[OF LamU.prems(1) LamU.hyps(2) nq LamU.hyps(6) LamU.hyps(10) LamU.hyps(11),
      folded LamU.hyps(12)]
  let ?W = "finsert (Inl \<gamma>) (finsert (Inr \<rho>) V)"
  have \<alpha>W: "Inl \<alpha> |\<notin>| ?W" and \<beta>W: "Inl \<beta> |\<notin>| ?W" using LamU.hyps(4,5,8,9) by auto
  note I = Lam_inv[OF S(3) S(2) \<alpha>W \<beta>W LamU.hyps(7)]
  have r1: "infer_res As (\<lbrace>x : TVar \<alpha>\<rbrace> env_drop x (esubst \<sigma> E)) (TVar \<beta>)
      (finsert (Inl \<alpha>) (finsert (Inl \<beta>) ?W)) \<theta>\<^sub>1 V\<^sub>1"
    using LamU.IH[OF I(1) refl] .
  from LamU.prems(2) obtain \<theta>\<^sub>2 where r: "r = Some (\<theta>\<^sub>2, V')" and \<theta>: "\<theta> = \<sigma> \<circ>\<^sub>s \<theta>\<^sub>1 \<circ>\<^sub>s \<theta>\<^sub>2"
    by (rule map_option_scompE)
  have u: "unify (tsubst \<theta>\<^sub>1 (tsubst \<sigma> C)) (tsubst \<theta>\<^sub>1 (TVar \<alpha> \<rightarrow> TVar \<beta>)) V\<^sub>1 (Some (\<theta>\<^sub>2, V'))"
    using LamU.hyps(14) r by simp
  have v: "valid_ty (tsubst \<theta>\<^sub>1 (tsubst \<sigma> C))" "valid_ty (tsubst \<theta>\<^sub>1 (TVar \<alpha> \<rightarrow> TVar \<beta>))"
    and f: "ftv (tsubst \<theta>\<^sub>1 (tsubst \<sigma> C)) \<union> ftv (tsubst \<theta>\<^sub>1 (TVar \<alpha> \<rightarrow> TVar \<beta>)) \<subseteq> fset V\<^sub>1"
    using I(2)[OF r1] by blast+
  have "res_on (ftv (tsubst \<theta>\<^sub>1 (tsubst \<sigma> C)) \<union> ftv (tsubst \<theta>\<^sub>1 (TVar \<alpha> \<rightarrow> TVar \<beta>))) V\<^sub>1 \<theta>\<^sub>2 V'"
    using v f u by (rule unify_res_on)
  then have "infer_res As (esubst \<sigma> E) (tsubst \<sigma> C) ?W (\<theta>\<^sub>1 \<circ>\<^sub>s \<theta>\<^sub>2) V'" by (rule I(3)[OF r1])
  then have "infer_res As E C V (\<sigma> \<circ>\<^sub>s (\<theta>\<^sub>1 \<circ>\<^sub>s \<theta>\<^sub>2)) V'" by (rule S(5))
  then show ?case unfolding \<theta> by (simp only: scomp_assoc)
next
  case (LamQ E x As \<alpha> V \<beta> \<rho> M \<theta>\<^sub>1 V\<^sub>1 C r)
  have q: "Inr (erow E) \<in> fset As" using LamQ.hyps(3) by simp
  note I = LamQ_inv[OF LamQ.prems(1) LamQ.hyps(1) q LamQ.hyps(4-8)]
  have r1: "infer_res (finsert (Inr \<rho>) (As |-| {|Inr (erow E)|})) (\<lbrace>x : TVar \<alpha>\<rbrace> Env (ebinds E) \<rho>) (TVar \<beta>)
      (finsert (Inl \<alpha>) (finsert (Inl \<beta>) (finsert (Inr \<rho>) V))) \<theta>\<^sub>1 V\<^sub>1"
    using LamQ.IH[OF I(1) refl] .
  from LamQ.prems(2) obtain \<theta>\<^sub>2 where r: "r = Some (\<theta>\<^sub>2, V')" and \<theta>: "\<theta> = \<theta>\<^sub>1 \<circ>\<^sub>s \<theta>\<^sub>2"
    by (rule map_option_scompE)
  have u: "unify (tsubst \<theta>\<^sub>1 C) (tsubst \<theta>\<^sub>1 (TVar \<alpha> \<rightarrow> TVar \<beta>)) V\<^sub>1 (Some (\<theta>\<^sub>2, V'))"
    using LamQ.hyps(10) r by simp
  have v: "valid_ty (tsubst \<theta>\<^sub>1 C)" "valid_ty (tsubst \<theta>\<^sub>1 (TVar \<alpha> \<rightarrow> TVar \<beta>))"
    and f: "ftv (tsubst \<theta>\<^sub>1 C) \<union> ftv (tsubst \<theta>\<^sub>1 (TVar \<alpha> \<rightarrow> TVar \<beta>)) \<subseteq> fset V\<^sub>1"
    using I(3)[OF r1] by blast+
  have "res_on (ftv (tsubst \<theta>\<^sub>1 C) \<union> ftv (tsubst \<theta>\<^sub>1 (TVar \<alpha> \<rightarrow> TVar \<beta>))) V\<^sub>1 \<theta>\<^sub>2 V'"
    using v f u by (rule unify_res_on)
  then show ?case unfolding \<theta> by (rule I(4)[OF r1])
next
  case (Id As V h E A r)
  note I = Id_unify_inv[OF Id.prems(1) Id.hyps(1)]
  have "unify (TEnv (esubst (rsubst As h) E)) A (V |\<union>| h |`| As) (Some (\<theta>, V'))"
    using Id.hyps(2) Id.prems(2) by simp
  then have "res_on (ftv (TEnv (esubst (rsubst As h) E)) \<union> ftv A) (V |\<union>| h |`| As) \<theta> V'"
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
  shows "svar \<theta> \<subseteq> (ftv_env E - fset As) \<union> ftv A \<union> (fset V' - fset V)"
    and "fset V \<subseteq> fset V'" and "svar \<theta> \<subseteq> fset V'" and "valid_subst \<theta>"
    and "ssubst_env \<theta> (sforall_set As E) = sforall_set As (esubst \<theta> E)"
proof -
  have r: "infer_res As E A V \<theta> V'" using assms(1) inv refl by (rule infer_res_Some)
  then show "svar \<theta> \<subseteq> (ftv_env E - fset As) \<union> ftv A \<union> (fset V' - fset V)"
    and "fset V \<subseteq> fset V'" and "svar \<theta> \<subseteq> fset V'" and "valid_subst \<theta>"
    by (simp_all add: infer_res_def res_on_def)
  have As: "\<forall>v \<in> fset As. v \<notin> svar \<theta>" using r inv by (rule infer_res_As)
  show "ssubst_env \<theta> (sforall_set As E) = sforall_set As (esubst \<theta> E)"
    using As by (rule ssubst_sforall_set)
qed

subsection \<open>Theorem 6: termination\<close>

text \<open>Fresh variables outside a finite used set: three different general type variables.
  Fresh environment type variables with given prohibited variables are \<open>fresh_evar\<close> of the base
  session, and the renaming of the quantified variables is \<open>fresh_ren_exists\<close>.\<close>

lemma fresh_tvars3:
  obtains \<alpha> \<beta> \<gamma> :: tvar where "Inl \<alpha> |\<notin>| V" "Inl \<beta> |\<notin>| V" "Inl \<gamma> |\<notin>| V"
    "\<alpha> \<noteq> \<beta>" "\<alpha> \<noteq> \<gamma>" "\<beta> \<noteq> \<gamma>"
proof -
  let ?X = "{\<alpha>. Inl \<alpha> \<in> fset V}"
  have fin: "finite ?X" by simp
  have f: "Inl (fresh_tvar ?X i) |\<notin>| V" for i using fresh_tvar_notin[OF fin, of i] by simp
  show ?thesis by (rule that[OF f[of 0] f[of 1] f[of 2]]) (simp_all add: fresh_tvar_def)
qed

text \<open>Theorem 6 (note G35 of part 1): the recursion is on the term, and unify terminates
  (Theorem 3).  In the relational formulation, a run of \<open>infer\<close> is a finite derivation, each
  call of unify is a finite sequence of transformations, and under the assumptions of
  Definition 25 there is a run: \<open>infer\<close> has a result, a pair or failure.\<close>

theorem Theorem_6: "infer_inv As E A V \<Longrightarrow> \<exists>r. infer As E M A V r"
proof (induction M arbitrary: As E A V)
  case (Var x)
  obtain h where h: "fresh_ren As V h" by (rule fresh_ren_exists)
  obtain \<rho> where \<rho>: "Inr \<rho> |\<notin>| V |\<union>| h |`| As" "pvar \<rho> = {|x|}" using fresh_evar by blast
  note I = Var_unify_inv[OF Var.prems h \<rho>]
  obtain r where "unify (TEnv (esubst (rsubst As h) E)) (TEnv (\<lbrace>x : A\<rbrace> Env fmempty \<rho>))
      (finsert (Inr \<rho>) (V |\<union>| h |`| As)) r"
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
      case xp: False
      obtain \<alpha> \<beta> \<gamma> where fr: "Inl \<alpha> |\<notin>| V" "Inl \<beta> |\<notin>| V" "Inl \<gamma> |\<notin>| V" "\<alpha> \<noteq> \<beta>" "\<alpha> \<noteq> \<gamma>" "\<beta> \<noteq> \<gamma>"
        by (rule fresh_tvars3)
      obtain \<rho> where \<rho>: "Inr \<rho> |\<notin>| V" "pvar \<rho> = finsert x (pvar (erow E))" using fresh_evar by blast
      show ?thesis
      proof (cases "Inr (erow E) |\<in>| As")
        case q: True
        note I = LamQ_inv[OF Lam.prems xn q[simplified] fr(1) fr(2) fr(4) \<rho>]
        let ?As' = "finsert (Inr \<rho>) (As |-| {|Inr (erow E)|})"
        let ?E' = "\<lbrace>x : TVar \<alpha>\<rbrace> Env (ebinds E) \<rho>"
        let ?W = "finsert (Inl \<alpha>) (finsert (Inl \<beta>) (finsert (Inr \<rho>) V))"
        from Lam.IH[OF I(1)] obtain r1 where r1: "infer ?As' ?E' M (TVar \<beta>) ?W r1" by blast
        show ?thesis
        proof (cases r1)
          case None
          have "infer As E (Lam x M) A V None"
            using xn xp q fr(1,2,4) \<rho> r1[unfolded None] by (rule infer.LamQ_fail)
          then show ?thesis by blast
        next
          case (Some p)
          obtain \<theta>\<^sub>1 V\<^sub>1 where p: "p = (\<theta>\<^sub>1, V\<^sub>1)" by (cases p)
          have r1': "infer ?As' ?E' M (TVar \<beta>) ?W (Some (\<theta>\<^sub>1, V\<^sub>1))" using r1 Some p by simp
          have res1: "infer_res ?As' ?E' (TVar \<beta>) ?W \<theta>\<^sub>1 V\<^sub>1" using r1' I(1) refl by (rule infer_res_Some)
          have v: "valid_ty (tsubst \<theta>\<^sub>1 A)" "valid_ty (tsubst \<theta>\<^sub>1 (TVar \<alpha> \<rightarrow> TVar \<beta>))"
            and f: "ftv (tsubst \<theta>\<^sub>1 A) \<union> ftv (tsubst \<theta>\<^sub>1 (TVar \<alpha> \<rightarrow> TVar \<beta>)) \<subseteq> fset V\<^sub>1"
            using I(3)[OF res1] by blast+
          obtain r where u: "unify (tsubst \<theta>\<^sub>1 A) (tsubst \<theta>\<^sub>1 (TVar \<alpha> \<rightarrow> TVar \<beta>)) V\<^sub>1 r"
            using Theorem_3(2)[OF v f] by blast
          have "infer As E (Lam x M) A V (map_option (\<lambda>(\<theta>\<^sub>2, V\<^sub>2). (\<theta>\<^sub>1 \<circ>\<^sub>s \<theta>\<^sub>2, V\<^sub>2)) r)"
            using xn xp q fr(1,2,4) \<rho> r1' u by (rule infer.LamQ)
          then show ?thesis by blast
        qed
      next
        case nq: False
        define \<sigma> where "\<sigma> = esingle (erow E) (\<lbrace>x : TVar \<gamma>\<rbrace> Env fmempty \<rho>)"
        note S = LamU_subst[OF Lam.prems xp nq[simplified] fr(3) \<rho>, folded \<sigma>_def]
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
            using xn xp nq fr \<rho> \<sigma>_def r1[unfolded None] by (rule infer.LamU_fail)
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
            using xn xp nq fr \<rho> \<sigma>_def r1' u by (rule infer.LamU)
          then show ?thesis by blast
        qed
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
  obtain h where h: "fresh_ren As V h" by (rule fresh_ren_exists)
  note I = Id_unify_inv[OF Id.prems h]
  obtain r where "unify (TEnv (esubst (rsubst As h) E)) A (V |\<union>| h |`| As) r"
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

text \<open>A substitution that touches no variable of \<open>S\<close> commutes with a substitution on \<open>S\<close>.\<close>

lemma srestrict_scomp_comm:
  assumes S: "\<forall>v \<in> S. v \<notin> svar \<theta>" and q: "sdom q \<subseteq> S"
  shows "q \<circ>\<^sub>s \<theta> = \<theta> \<circ>\<^sub>s srestrict (q \<circ>\<^sub>s \<theta>) S"
proof (rule subst_eqI)
  fix v
  show "vimg (q \<circ>\<^sub>s \<theta>) v = vimg (\<theta> \<circ>\<^sub>s srestrict (q \<circ>\<^sub>s \<theta>) S) v"
  proof (cases "v \<in> S")
    case True
    then have "v \<notin> sdom \<theta>" using S sdom_subset_svar by blast
    then have "vimg \<theta> v = var_ty v" by (simp add: in_sdom_vimg)
    then show ?thesis using True by (simp add: vimg_srestrict)
  next
    case False
    then have "v \<notin> sdom q" using q by blast
    then have qv: "vimg q v = var_ty v" by (simp add: in_sdom_vimg)
    have "sdom (srestrict (q \<circ>\<^sub>s \<theta>) S) \<inter> ftv (vimg \<theta> v) = {}"
      using ftv_vimg_svar[of \<theta> v] S False by (auto simp: sdom_srestrict)
    then have "tsubst (srestrict (q \<circ>\<^sub>s \<theta>) S) (vimg \<theta> v) = vimg \<theta> v" by (rule tsubst_idle)
    then show ?thesis using qv by simp
  qed
qed

text \<open>The renamed context \<open>E[\<nu>\<^sub>i := \<nu>'\<^sub>i]\<close> of the cases \<open>x\<close> and \<open>id\<close>, after \<open>\<theta>\<close>, is an instance of
  \<open>(\<forall>\<nu>\<^sub>1\<dots>\<forall>\<nu>\<^sub>n.E)\<theta>\<close> (note H19): the instantiation is the renaming followed by \<open>\<theta>\<close>, which is a type
  substitution, since the fresh environment type variables have the prohibited variables of
  the quantified ones.\<close>

lemma rename_inst:
  assumes As: "\<forall>v \<in> fset As. v \<notin> svar \<theta>" and q: "sdom q \<subseteq> fset As"
  shows "esubst \<theta> (esubst q E) = sinst_env (q \<circ>\<^sub>s \<theta>) (sforall_set As (esubst \<theta> E))"
proof -
  have eq: "q \<circ>\<^sub>s \<theta> = \<theta> \<circ>\<^sub>s srestrict (q \<circ>\<^sub>s \<theta>) (fset As)" using As q by (rule srestrict_scomp_comm)
  have "esubst \<theta> (esubst q E) = esubst (q \<circ>\<^sub>s \<theta>) E" by (simp add: esubst_scomp)
  also have "\<dots> = esubst (\<theta> \<circ>\<^sub>s srestrict (q \<circ>\<^sub>s \<theta>) (fset As)) E"
    using eq by (rule arg_cong[where f = "\<lambda>\<sigma>. esubst \<sigma> E"])
  also have "\<dots> = sinst_env (q \<circ>\<^sub>s \<theta>) (sforall_set As (esubst \<theta> E))"
    by (simp add: esubst_scomp sinst_env_sforall_set)
  finally show ?thesis .
qed

text \<open>The case \<open>\<lambda>x.M\<close>, for a context \<open>E\<^sub>0\<close> that binds \<open>x\<close> (Theorem 7, case (2); note G37 of part 1):
  the first form of rule Lam.\<close>

lemma Lam_sound:
  assumes x: "elookup E\<^sub>0 x = Some A\<^sub>0" and vE: "valid_env E\<^sub>0" and to: "tail_only (sforall_set As E\<^sub>0)"
    and v1: "valid_subst \<theta>\<^sub>1" and v2: "valid_subst \<theta>\<^sub>2"
    and As1: "\<forall>v \<in> fset As. v \<notin> svar \<theta>\<^sub>1" and As2: "\<forall>v \<in> fset As. v \<notin> svar \<theta>\<^sub>2"
    and \<alpha>As: "Inl \<alpha> \<notin> fset As"
    and IH: "sforall_set As (esubst \<theta>\<^sub>1 (\<lbrace>x : TVar \<alpha>\<rbrace> env_drop x E\<^sub>0)) \<triangleright> M : tsubst \<theta>\<^sub>1 (TVar \<beta>)"
    and u: "tsubst \<theta>\<^sub>2 (tsubst \<theta>\<^sub>1 C\<^sub>0) = tsubst \<theta>\<^sub>2 (tsubst \<theta>\<^sub>1 (TVar \<alpha> \<rightarrow> TVar \<beta>))"
  shows "sforall_set As (esubst (\<theta>\<^sub>1 \<circ>\<^sub>s \<theta>\<^sub>2) E\<^sub>0) \<triangleright> Lam x M : tsubst (\<theta>\<^sub>1 \<circ>\<^sub>s \<theta>\<^sub>2) C\<^sub>0"
proof -
  let ?\<theta> = "\<theta>\<^sub>1 \<circ>\<^sub>s \<theta>\<^sub>2"
  have v: "valid_subst ?\<theta>" using v1 v2 by (rule valid_scomp)
  have As: "\<forall>v \<in> fset As. v \<notin> svar ?\<theta>" using As1 As2 by (rule svar_scomp_As)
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
  obtain m t where F: "sforall_set As (esubst ?\<theta> (env_drop x E\<^sub>0)) = SE m t"
    by (cases "sforall_set As (esubst ?\<theta> (env_drop x E\<^sub>0))")
  have \<alpha>i: "\<forall>v \<in> fset As. v \<notin> ftv (tsubst ?\<theta> (TVar \<alpha>))"
    using ftv_fst_svar[of ?\<theta> \<alpha>] As \<alpha>As by auto
  have eqM: "sforall_set As (esubst ?\<theta> (\<lbrace>x : TVar \<alpha>\<rbrace> env_drop x E\<^sub>0)) =
      SE (fmupd x (smono (tsubst ?\<theta> (TVar \<alpha>))) m) t"
    by (simp only: ext1 sforall_set_ext[OF F] sgen_idle[OF \<alpha>i])
  have M': "SE (fmupd x (smono (tsubst ?\<theta> (TVar \<alpha>))) m) t \<triangleright> M : tsubst ?\<theta> (TVar \<beta>)"
    using M by (simp only: eqM)
  let ?c = "sgen (fset As) (smono (tsubst ?\<theta> A\<^sub>0))"
  have vc: "valid_sty ?c" using v vA0 by (simp add: valid_tsubst valid_sclose_map)
  have "esubst ?\<theta> E\<^sub>0 = esubst ?\<theta> (\<lbrace>x : A\<^sub>0\<rbrace> env_drop x E\<^sub>0)" using x by (simp add: env_ext_drop)
  also have "\<dots> = \<lbrace>x : tsubst ?\<theta> A\<^sub>0\<rbrace> esubst ?\<theta> (env_drop x E\<^sub>0)" using v xp' by (rule esubst_ext)
  finally have eqE: "sforall_set As (esubst ?\<theta> E\<^sub>0) = SE (fmupd x ?c m) t"
    by (simp only: sforall_set_ext[OF F])
  have toE: "tail_only (SE (fmupd x ?c m) t)"
    using tail_only_sforall_set_esubst[OF to As] by (simp only: eqE)
  have L: "SE (fmupd x ?c m) t \<triangleright> Lam x M : tsubst ?\<theta> (TVar \<alpha>) \<rightarrow> tsubst ?\<theta> (TVar \<beta>)"
    using M' vc toE by (rule sdtyping.Lam)
  have eqC: "tsubst ?\<theta> C\<^sub>0 = tsubst ?\<theta> (TVar \<alpha>) \<rightarrow> tsubst ?\<theta> (TVar \<beta>)"
    using u by (simp add: tsubst_scomp)
  show ?thesis using L by (simp only: eqE eqC)
qed

text \<open>The bindings of the context of rule \<open>LamQ\<close>: \<open>\<rho>\<close> and the quantified tail \<open>\<rho>'\<close> occur in none of
  them after a substitution that touches neither of them.\<close>

lemma LamQ_ctx:
  assumes q: "Inr (erow E) \<in> fset As" and to: "tail_only (sforall_set As E)"
    and \<rho>E: "Inr \<rho> \<notin> ftv_env E" and \<rho>As: "Inr \<rho> \<notin> fset As"
    and As\<theta>: "\<forall>v \<in> fset As. v \<notin> svar \<theta>" and \<rho>\<theta>: "Inr \<rho> \<notin> svar \<theta>"
  shows "fmmap (sgen (fset (finsert (Inr \<rho>) (As |-| {|Inr (erow E)|})))) (fmmap smono (fmmap (tsubst \<theta>) (ebinds E))) =
      fmmap (sgen (fset As)) (fmmap smono (fmmap (tsubst \<theta>) (ebinds E)))"
proof -
  let ?As' = "finsert (Inr \<rho>) (As |-| {|Inr (erow E)|})"
  have tl: "Inr (erow E) \<notin> ftv A" if "elookup E y = Some A" for y A
    using to q that by (simp add: tail_only_sforall_set)
  have gen_eq: "sgen (fset ?As') (smono (tsubst \<theta> A)) = sgen (fset As) (smono (tsubst \<theta> A))"
    if A: "elookup E y = Some A" for y A
  proof (rule sgen_smono_cong)
    fix v
    assume v: "v \<in> ftv (tsubst \<theta> A)"
    have "ftv (tsubst \<theta> A) \<subseteq> ftv A \<union> svar \<theta>" by (rule ftv_tsubst_svar)
    moreover have "ftv A \<subseteq> ftv_env E" using A by (rule ftv_elookup_subset)
    ultimately have "v \<noteq> Inr \<rho>" and "v \<noteq> Inr (erow E)" using v \<rho>E \<rho>\<theta> tl[OF A] As\<theta> q by blast+
    then show "v \<in> fset ?As' \<longleftrightarrow> v \<in> fset As" by auto
  qed
  have "fmmap (sgen (fset ?As')) (fmmap smono (fmmap (tsubst \<theta>) (ebinds E))) =
      fmmap (\<lambda>A. sgen (fset ?As') (smono (tsubst \<theta> A))) (ebinds E)"
    by (simp add: fmap.map_comp o_def)
  also have "\<dots> = fmmap (\<lambda>A. sgen (fset As) (smono (tsubst \<theta> A))) (ebinds E)"
  proof (rule fmap.map_cong0)
    fix A
    assume "A \<in> fmran' (ebinds E)"
    then obtain y where "elookup E y = Some A" by (auto simp: fmlookup_ran'_iff)
    then show "sgen (fset ?As') (smono (tsubst \<theta> A)) = sgen (fset As) (smono (tsubst \<theta> A))"
      by (rule gen_eq)
  qed
  also have "\<dots> = fmmap (sgen (fset As)) (fmmap smono (fmmap (tsubst \<theta>) (ebinds E)))"
    by (simp add: fmap.map_comp o_def)
  finally show ?thesis .
qed

text \<open>The case \<open>\<lambda>x.M\<close> when \<open>E\<close> has no \<open>x\<close>-binding and its tail \<open>\<rho>'\<close> is quantified (note H19): the
  second form of rule Lam, for a substitution \<open>\<theta>\<close> that touches neither the quantified variables
  nor the fresh tail \<open>\<rho>\<close>.  The quantified set of the premise has \<open>\<rho>\<close> in place of \<open>\<rho>'\<close>; neither of
  them occurs in the substituted bindings.\<close>

lemma LamQ_sound:
  assumes xn: "elookup E x = None" and xp: "x |\<notin>| pvar (erow E)" and q: "Inr (erow E) \<in> fset As"
    and vE: "valid_env E" and to: "tail_only (sforall_set As E)"
    and \<rho>E: "Inr \<rho> \<notin> ftv_env E" and \<rho>As: "Inr \<rho> \<notin> fset As" and p\<rho>: "pvar \<rho> = finsert x (pvar (erow E))"
    and v\<theta>: "valid_subst \<theta>" and As\<theta>: "\<forall>v \<in> fset As. v \<notin> svar \<theta>" and \<rho>\<theta>: "Inr \<rho> \<notin> svar \<theta>"
    and \<alpha>As: "Inl \<alpha> \<notin> fset As"
    and M: "sforall_set (finsert (Inr \<rho>) (As |-| {|Inr (erow E)|})) (esubst \<theta> (\<lbrace>x : TVar \<alpha>\<rbrace> Env (ebinds E) \<rho>)) \<triangleright>
      M : tsubst \<theta> (TVar \<beta>)"
    and u: "tsubst \<theta> C = tsubst \<theta> (TVar \<alpha> \<rightarrow> TVar \<beta>)"
  shows "sforall_set As (esubst \<theta> E) \<triangleright> Lam x M : tsubst \<theta> C"
proof -
  let ?As' = "finsert (Inr \<rho>) (As |-| {|Inr (erow E)|})"
  let ?\<rho>' = "erow E"
  have \<rho>dom: "Inr \<rho> \<notin> sdom \<theta>" using \<rho>\<theta> sdom_subset_svar by blast
  have \<rho>'dom: "Inr ?\<rho>' \<notin> sdom \<theta>" using As\<theta> q sdom_subset_svar by blast
  have s\<rho>: "snd \<theta> \<rho> = Env fmempty \<rho>" using \<rho>dom by (simp add: in_sdom_iff)
  have s\<rho>': "snd \<theta> ?\<rho>' = Env fmempty ?\<rho>'" using \<rho>'dom by (simp add: in_sdom_iff)
  let ?m = "fmmap (tsubst \<theta>) (ebinds E)"
  let ?n = "fmmap (sgen (fset As)) (fmmap smono ?m)"
  have eE: "esubst \<theta> E = Env ?m ?\<rho>'" using s\<rho>' by (cases E) simp
  have x\<rho>: "x |\<in>| pvar \<rho>" using p\<rho> by simp
  have eE': "esubst \<theta> (\<lbrace>x : TVar \<alpha>\<rbrace> Env (ebinds E) \<rho>) = \<lbrace>x : tsubst \<theta> (TVar \<alpha>)\<rbrace> Env ?m \<rho>"
  proof -
    have "esubst \<theta> (\<lbrace>x : TVar \<alpha>\<rbrace> Env (ebinds E) \<rho>) = \<lbrace>x : tsubst \<theta> (TVar \<alpha>)\<rbrace> esubst \<theta> (Env (ebinds E) \<rho>)"
      using v\<theta> x\<rho> by (intro esubst_ext) simp_all
    moreover have "esubst \<theta> (Env (ebinds E) \<rho>) = Env ?m \<rho>" using s\<rho> by simp
    ultimately show ?thesis by simp
  qed
  have mm: "fmmap (sgen (fset ?As')) (fmmap smono ?m) = ?n"
    by (rule LamQ_ctx[OF q to \<rho>E \<rho>As As\<theta> \<rho>\<theta>])
  have ctxC: "sforall_set As (esubst \<theta> E) = SE ?n (TBnd ?\<rho>')"
    using q by (simp add: eE sforall_set_SE)
  have \<alpha>i: "\<forall>v \<in> fset ?As'. v \<notin> ftv (tsubst \<theta> (TVar \<alpha>))"
    using ftv_fst_svar[of \<theta> \<alpha>] As\<theta> \<rho>\<theta> \<alpha>As by auto
  have ctx0: "sforall_set ?As' (Env ?m \<rho>) = SE ?n (TBnd \<rho>)"
    using mm by (simp add: sforall_set_SE)
  have ctxP: "sforall_set ?As' (\<lbrace>x : tsubst \<theta> (TVar \<alpha>)\<rbrace> Env ?m \<rho>) =
      SE (fmupd x (smono (tsubst \<theta> (TVar \<alpha>))) ?n) (TBnd \<rho>)"
    by (simp only: sforall_set_ext[OF ctx0] sgen_idle[OF \<alpha>i])
  have xn': "x |\<notin>| fmdom ?n" using xn by (simp add: elookup_None_iff)
  have Btv: "Inr \<rho> \<notin> Btv_env (SE ?n (TBnd ?\<rho>'))"
    unfolding Btv_env_iff using \<rho>As q by (auto simp: Btv_sgen_smono)
  have toC: "tail_only (SE ?n (TBnd ?\<rho>'))"
    using tail_only_sforall_set_esubst[OF to As\<theta>] by (simp only: ctxC)
  have prem: "SE (fmupd x (smono (tsubst \<theta> (TVar \<alpha>))) ?n) (TBnd \<rho>) \<triangleright> M : tsubst \<theta> (TVar \<beta>)"
    using M by (simp only: eE' ctxP)
  have L: "SE ?n (TBnd ?\<rho>') \<triangleright> Lam x M : tsubst \<theta> (TVar \<alpha>) \<rightarrow> tsubst \<theta> (TVar \<beta>)"
    using prem xn' xp p\<rho> Btv toC by (rule sdtyping.LamU)
  have eqC: "tsubst \<theta> C = tsubst \<theta> (TVar \<alpha>) \<rightarrow> tsubst \<theta> (TVar \<beta>)" using u by simp
  show ?thesis using L by (simp only: ctxC eqC)
qed

text \<open>The case \<open>M \<circ> N\<close> (Theorem 7, case (5); note H19): a variable quantified by the second call is
  quantified by the closure of the context after both calls.  It occurs in one place of \<open>\<rho>\<theta>\<^sub>1\<close>,
  a binding or the tail, and \<open>\<theta>\<^sub>2\<close> does not touch it, so it occurs in the same place of
  \<open>\<rho>\<theta>\<^sub>1\<theta>\<^sub>2\<close>.\<close>

lemma clos_vars_esubst:
  assumes v: "valid_subst \<theta>" and vH: "valid_env H" and wQ: "w \<in> clos_vars H F"
    and w\<theta>: "w \<notin> svar \<theta>" and wF: "w \<notin> F'"
  shows "w \<in> clos_vars (esubst \<theta> H) F'"
proof -
  let ?H' = "esubst \<theta> H"
  let ?R = "snd \<theta> (erow H)"
  have wdom: "w \<notin> sdom \<theta>" using w\<theta> sdom_subset_svar by blast
  have noR: "w \<notin> ftv B" if R: "elookup ?R y = Some B" for y B
  proof
    assume wB: "w \<in> ftv B"
    have "ftv B \<subseteq> ftv_env ?R" using R by (rule ftv_elookup_subset)
    with wB have wR: "w \<in> ftv (vimg \<theta> (Inr (erow H)))" by auto
    show False
    proof (cases "Inr (erow H) \<in> sdom \<theta>")
      case True
      then have "ftv (vimg \<theta> (Inr (erow H))) \<subseteq> svar \<theta>" by (rule ftv_vimg_subset_svar)
      with wR w\<theta> show False by blast
    next
      case False
      then have "?R = Env fmempty (erow H)" by (simp add: in_sdom_iff)
      with R show False by simp
    qed
  qed
  have img: "w \<in> ftv (tsubst \<theta> A) \<longleftrightarrow> w \<in> ftv A" if A: "elookup H y = Some A" for y A
  proof
    assume "w \<in> ftv (tsubst \<theta> A)"
    then obtain u where u: "u \<in> ftv A" and wu: "w \<in> ftv (vimg \<theta> u)" using ftv_tsubst by blast
    show "w \<in> ftv A"
    proof (cases "u \<in> sdom \<theta>")
      case True
      then have "ftv (vimg \<theta> u) \<subseteq> svar \<theta>" by (rule ftv_vimg_subset_svar)
      with wu w\<theta> show ?thesis by blast
    next
      case False
      then have "vimg \<theta> u = var_ty u" by (simp add: in_sdom_vimg)
      with wu u show ?thesis by simp
    qed
  next
    assume wA: "w \<in> ftv A"
    have vA: "valid_ty A" using vH A by (rule valid_ty_elookup)
    have "ftv (vimg \<theta> w) \<subseteq> ftv (tsubst \<theta> A)" using v vA wA by (rule ftv_vimg_tsubst)
    moreover have "vimg \<theta> w = var_ty w" using wdom by (simp add: in_sdom_vimg)
    ultimately show "w \<in> ftv (tsubst \<theta> A)" by simp
  qed
  have wF0: "w \<notin> F" and op: "one_place H w" using wQ by (simp_all add: clos_vars_def)
  have "one_place ?H' w"
  proof (cases "w = Inr (erow H)")
    case True
    then have "Inr (erow H) \<notin> sdom \<theta>" using wdom by simp
    then have R: "?R = Env fmempty (erow H)" by (simp add: in_sdom_iff)
    have row: "erow ?H' = erow H" using R by (cases H) simp
    have none: "\<forall>y A. elookup H y = Some A \<longrightarrow> w \<notin> ftv A" using op True by (simp add: one_place_def)
    have "\<forall>y B. elookup ?H' y = Some B \<longrightarrow> w \<notin> ftv B"
    proof (intro allI impI)
      fix y B
      assume B: "elookup ?H' y = Some B"
      have "y |\<notin>| edom ?R" using R by simp
      then obtain A where A: "elookup H y = Some A" and BA: "B = tsubst \<theta> A"
        using B by (auto simp: elookup_esubst)
      show "w \<notin> ftv B" using img[OF A] none A BA by blast
    qed
    then show ?thesis using True row by (simp add: one_place_def)
  next
    case False
    have "\<exists>!y. \<exists>A. elookup H y = Some A \<and> w \<in> ftv A" using op False by (simp add: one_place_def)
    then obtain y0 A0 where y0: "elookup H y0 = Some A0" "w \<in> ftv A0"
      and uniq: "\<And>y A. elookup H y = Some A \<Longrightarrow> w \<in> ftv A \<Longrightarrow> y = y0"
      by blast
    have ne: "w \<noteq> Inr (erow ?H')"
    proof (cases "Inr (erow H) \<in> sdom \<theta>")
      case True
      have "Inr (erow ?R) \<in> ftv (vimg \<theta> (Inr (erow H)))" by (cases ?R) simp
      moreover have "ftv (vimg \<theta> (Inr (erow H))) \<subseteq> svar \<theta>" using True by (rule ftv_vimg_subset_svar)
      moreover have "erow ?H' = erow ?R" by (cases H) simp
      ultimately show ?thesis using w\<theta> by auto
    next
      case rF: False
      then have "?R = Env fmempty (erow H)" by (simp add: in_sdom_iff)
      then have "erow ?H' = erow H" by (cases H) simp
      with False show ?thesis by simp
    qed
    have y0R: "y0 |\<notin>| edom ?R"
    proof -
      have "y0 |\<in>| edom H" using y0(1) by (cases H) (auto intro: fmdomI)
      then have "y0 |\<in>| pvar (erow H)" by (rule edom_pvar[OF vH])
      moreover have "edom ?R |\<inter>| pvar (erow H) = {||}" using v by (rule valid_substD(3))
      ultimately show ?thesis by auto
    qed
    have e0: "elookup ?H' y0 = Some (tsubst \<theta> A0)" using y0R y0(1) by (simp add: elookup_esubst)
    have "\<exists>!y. \<exists>B. elookup ?H' y = Some B \<and> w \<in> ftv B"
    proof (rule ex1I[of _ y0])
      show "\<exists>B. elookup ?H' y0 = Some B \<and> w \<in> ftv B" using e0 img[OF y0(1)] y0(2) by blast
    next
      fix y
      assume "\<exists>B. elookup ?H' y = Some B \<and> w \<in> ftv B"
      then obtain B where B: "elookup ?H' y = Some B" and wB: "w \<in> ftv B" by blast
      show "y = y0"
      proof (cases "y |\<in>| edom ?R")
        case True
        then have "elookup ?R y = Some B" using B by (simp add: elookup_esubst)
        with noR wB show ?thesis by blast
      next
        case False
        then obtain A where A: "elookup H y = Some A" and BA: "B = tsubst \<theta> A"
          using B by (auto simp: elookup_esubst)
        have "w \<in> ftv A" using img[OF A] wB BA by blast
        with A show ?thesis by (rule uniq)
      qed
    qed
    then show ?thesis using ne by (simp add: one_place_def)
  qed
  with wF show ?thesis by (simp add: clos_vars_def)
qed

subsection \<open>Theorem 7: soundness\<close>

text \<open>Theorem 7 (note H19): under the assumptions of Definition 25, an output \<open>(\<theta>, V')\<close> of
  \<open>infer({\<nu>\<^sub>1, \<dots>, \<nu>\<^sub>n}, E, M, A, V)\<close> gives \<open>(\<forall>\<nu>\<^sub>1\<dots>\<forall>\<nu>\<^sub>n.E)\<theta> \<triangleright> M : A\<theta>\<close>.  By Lemma 9 the context is
  \<open>\<forall>\<nu>\<^sub>1\<dots>\<forall>\<nu>\<^sub>n.(E\<theta>)\<close>, and the proof is by induction on the derivation of \<open>infer\<close>, with Lemma 8 for
  the later substitutions.\<close>

lemma infer_sound:
  "infer As E M A V r \<Longrightarrow> infer_inv As E A V \<Longrightarrow> r = Some (\<theta>, V') \<Longrightarrow>
    sforall_set As (esubst \<theta> E) \<triangleright> M : tsubst \<theta> A"
proof (induction arbitrary: \<theta> V' rule: infer.induct)
  case (Var As V h \<rho> x E A r)
  have der: "infer As E (Var x) A V r" using Var.hyps by (rule infer.Var)
  have res: "infer_res As E A V \<theta> V'" using der Var.prems by (rule infer_res_Some)
  have As: "\<forall>v \<in> fset As. v \<notin> svar \<theta>" using res Var.prems(1) by (rule infer_res_As)
  have v: "valid_subst \<theta>" using res by (simp add: infer_res_def res_on_def)
  have vE: "valid_env E" and to: "tail_only (sforall_set As E)"
    using Var.prems(1) by (simp_all add: infer_inv_def)
  have ok: "\<forall>v \<in> fset As. gen_name_ok v (h v)" using Var.hyps(1) by (simp add: fresh_ren_def)
  have u: "unify (TEnv (esubst (rsubst As h) E)) (TEnv (\<lbrace>x : A\<rbrace> Env fmempty \<rho>))
      (finsert (Inr \<rho>) (V |\<union>| h |`| As)) (Some (\<theta>, V'))"
    using Var.hyps(4) Var.prems(2) by simp
  have eq: "esubst \<theta> (esubst (rsubst As h) E) = esubst \<theta> (\<lbrace>x : A\<rbrace> Env fmempty \<rho>)"
    using Theorem_4(1)[OF u] by simp
  have xp: "x |\<in>| pvar (erow (Env fmempty \<rho>))" using Var.hyps(3) by simp
  let ?\<phi> = "rsubst As h \<circ>\<^sub>s \<theta>"
  have "sinst_env ?\<phi> (sforall_set As (esubst \<theta> E)) = esubst \<theta> (esubst (rsubst As h) E)"
    by (rule rename_inst[OF As sdom_rsubst[OF ok], symmetric])
  also have "\<dots> = esubst \<theta> (\<lbrace>x : A\<rbrace> Env fmempty \<rho>)" by (rule eq)
  also have "\<dots> = \<lbrace>x : tsubst \<theta> A\<rbrace> esubst \<theta> (Env fmempty \<rho>)" using v xp by (rule esubst_ext)
  finally have lk: "elookup (sinst_env ?\<phi> (sforall_set As (esubst \<theta> E))) x = Some (tsubst \<theta> A)"
    by simp
  have vs: "valid_senv (sforall_set As (esubst \<theta> E))" using v vE by (simp add: valid_esubst)
  have to': "tail_only (sforall_set As (esubst \<theta> E))" using to As by (rule tail_only_sforall_set_esubst)
  have vf: "valid_inst ?\<phi>" by (rule valid_subst_inst[OF valid_scomp[OF valid_rsubst[OF ok] v]])
  show ?case using vs to' vf lk by (rule sdtyping.Var)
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
  have As2: "\<forall>v \<in> fset As. v \<notin> svar \<theta>\<^sub>2" using r2 I(2)[OF r1] by (rule infer_res_As)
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
  have As1: "\<forall>v \<in> fset As. v \<notin> svar \<theta>\<^sub>1" using r1 inv1 by (rule infer_res_As)
  have AsV: "fset As \<subseteq> fset V" and AsC: "\<forall>v \<in> fset As. v \<notin> ftv C"
    and vE: "valid_env E" and to: "tail_only (sforall_set As E)"
    using LamB.prems(1) by (simp_all add: infer_inv_def)
  have VV1: "fset V \<subseteq> fset V\<^sub>1" and s1V: "svar \<theta>\<^sub>1 \<subseteq> fset V\<^sub>1"
    using r1 by (auto simp: infer_res_def res_on_def)
  have \<alpha>As: "Inl \<alpha> \<notin> fset As" and \<beta>As: "Inl \<beta> \<notin> fset As" using LamB.hyps(2,3) AsV by auto
  have As2: "\<forall>v \<in> fset As. v \<notin> svar \<theta>\<^sub>2"
  proof (rule res_on_As[OF ru])
    show "fset As \<subseteq> fset V\<^sub>1" using AsV VV1 by blast
    have "ftv (tsubst \<theta>\<^sub>1 C) \<subseteq> ftv C \<union> svar \<theta>\<^sub>1" by (rule ftv_tsubst_svar)
    moreover have "ftv (tsubst \<theta>\<^sub>1 (TVar \<alpha> \<rightarrow> TVar \<beta>)) \<subseteq> ftv (TVar \<alpha> \<rightarrow> TVar \<beta>) \<union> svar \<theta>\<^sub>1"
      by (rule ftv_tsubst_svar)
    ultimately show "\<forall>v \<in> fset As. v \<notin> ftv (tsubst \<theta>\<^sub>1 C) \<union> ftv (tsubst \<theta>\<^sub>1 (TVar \<alpha> \<rightarrow> TVar \<beta>))"
      using AsC As1 \<alpha>As \<beta>As by auto
  qed
  have v1: "valid_subst \<theta>\<^sub>1" using r1 by (simp add: infer_res_def res_on_def)
  have v2: "valid_subst \<theta>\<^sub>2" using ru by (simp add: res_on_def)
  have IH: "sforall_set As (esubst \<theta>\<^sub>1 (\<lbrace>x : TVar \<alpha>\<rbrace> env_drop x E)) \<triangleright> M : tsubst \<theta>\<^sub>1 (TVar \<beta>)"
    using LamB.IH[OF I(1) refl] .
  have eq: "tsubst \<theta>\<^sub>2 (tsubst \<theta>\<^sub>1 C) = tsubst \<theta>\<^sub>2 (tsubst \<theta>\<^sub>1 (TVar \<alpha> \<rightarrow> TVar \<beta>))"
    using Theorem_4(1)[OF u] .
  show ?case unfolding \<theta>
    using LamB.hyps(1) vE to v1 v2 As1 As2 \<alpha>As IH eq by (rule Lam_sound)
next
  case (LamU E x As \<alpha> V \<beta> \<gamma> \<rho> \<sigma> M \<theta>\<^sub>1 V\<^sub>1 C r)
  have nq: "Inr (erow E) \<notin> fset As" using LamU.hyps(3) by simp
  note S = LamU_subst[OF LamU.prems(1) LamU.hyps(2) nq LamU.hyps(6) LamU.hyps(10) LamU.hyps(11),
      folded LamU.hyps(12)]
  let ?W = "finsert (Inl \<gamma>) (finsert (Inr \<rho>) V)"
  have \<alpha>W: "Inl \<alpha> |\<notin>| ?W" and \<beta>W: "Inl \<beta> |\<notin>| ?W" using LamU.hyps(4,5,8,9) by auto
  note I = Lam_inv[OF S(3) S(2) \<alpha>W \<beta>W LamU.hyps(7)]
  have r1: "infer_res As (\<lbrace>x : TVar \<alpha>\<rbrace> env_drop x (esubst \<sigma> E)) (TVar \<beta>)
      (finsert (Inl \<alpha>) (finsert (Inl \<beta>) ?W)) \<theta>\<^sub>1 V\<^sub>1"
    using LamU.hyps(13) I(1) refl by (rule infer_res_Some)
  from LamU.prems(2) obtain \<theta>\<^sub>2 where r: "r = Some (\<theta>\<^sub>2, V')" and \<theta>: "\<theta> = \<sigma> \<circ>\<^sub>s \<theta>\<^sub>1 \<circ>\<^sub>s \<theta>\<^sub>2"
    by (rule map_option_scompE)
  have u: "unify (tsubst \<theta>\<^sub>1 (tsubst \<sigma> C)) (tsubst \<theta>\<^sub>1 (TVar \<alpha> \<rightarrow> TVar \<beta>)) V\<^sub>1 (Some (\<theta>\<^sub>2, V'))"
    using LamU.hyps(14) r by simp
  have vf: "valid_ty (tsubst \<theta>\<^sub>1 (tsubst \<sigma> C))" "valid_ty (tsubst \<theta>\<^sub>1 (TVar \<alpha> \<rightarrow> TVar \<beta>))"
    "ftv (tsubst \<theta>\<^sub>1 (tsubst \<sigma> C)) \<union> ftv (tsubst \<theta>\<^sub>1 (TVar \<alpha> \<rightarrow> TVar \<beta>)) \<subseteq> fset V\<^sub>1"
    using I(2)[OF r1] by blast+
  have ru: "res_on (ftv (tsubst \<theta>\<^sub>1 (tsubst \<sigma> C)) \<union> ftv (tsubst \<theta>\<^sub>1 (TVar \<alpha> \<rightarrow> TVar \<beta>))) V\<^sub>1 \<theta>\<^sub>2 V'"
    using vf u by (rule unify_res_on)
  have As1: "\<forall>v \<in> fset As. v \<notin> svar \<theta>\<^sub>1" using r1 I(1) by (rule infer_res_As)
  have inv0: "infer_inv As (esubst \<sigma> E) (tsubst \<sigma> C) ?W" by (rule S(3))
  have AsV: "fset As \<subseteq> fset ?W" and AsC: "\<forall>v \<in> fset As. v \<notin> ftv (tsubst \<sigma> C)"
    and vE: "valid_env (esubst \<sigma> E)" and to: "tail_only (sforall_set As (esubst \<sigma> E))"
    using inv0 by (simp_all add: infer_inv_def)
  have VV1: "fset ?W \<subseteq> fset V\<^sub>1" using r1 by (auto simp: infer_res_def res_on_def)
  have \<alpha>As: "Inl \<alpha> \<notin> fset As" and \<beta>As: "Inl \<beta> \<notin> fset As" using \<alpha>W \<beta>W AsV by auto
  have As2: "\<forall>v \<in> fset As. v \<notin> svar \<theta>\<^sub>2"
  proof (rule res_on_As[OF ru])
    show "fset As \<subseteq> fset V\<^sub>1" using AsV VV1 by blast
    have "ftv (tsubst \<theta>\<^sub>1 (tsubst \<sigma> C)) \<subseteq> ftv (tsubst \<sigma> C) \<union> svar \<theta>\<^sub>1" by (rule ftv_tsubst_svar)
    moreover have "ftv (tsubst \<theta>\<^sub>1 (TVar \<alpha> \<rightarrow> TVar \<beta>)) \<subseteq> ftv (TVar \<alpha> \<rightarrow> TVar \<beta>) \<union> svar \<theta>\<^sub>1"
      by (rule ftv_tsubst_svar)
    ultimately show "\<forall>v \<in> fset As. v \<notin> ftv (tsubst \<theta>\<^sub>1 (tsubst \<sigma> C)) \<union>
        ftv (tsubst \<theta>\<^sub>1 (TVar \<alpha> \<rightarrow> TVar \<beta>))"
      using AsC As1 \<alpha>As \<beta>As by auto
  qed
  have v1: "valid_subst \<theta>\<^sub>1" using r1 by (simp add: infer_res_def res_on_def)
  have v2: "valid_subst \<theta>\<^sub>2" using ru by (simp add: res_on_def)
  have IH: "sforall_set As (esubst \<theta>\<^sub>1 (\<lbrace>x : TVar \<alpha>\<rbrace> env_drop x (esubst \<sigma> E))) \<triangleright> M : tsubst \<theta>\<^sub>1 (TVar \<beta>)"
    using LamU.IH[OF I(1) refl] .
  have eq: "tsubst \<theta>\<^sub>2 (tsubst \<theta>\<^sub>1 (tsubst \<sigma> C)) = tsubst \<theta>\<^sub>2 (tsubst \<theta>\<^sub>1 (TVar \<alpha> \<rightarrow> TVar \<beta>))"
    using Theorem_4(1)[OF u] .
  have "sforall_set As (esubst (\<theta>\<^sub>1 \<circ>\<^sub>s \<theta>\<^sub>2) (esubst \<sigma> E)) \<triangleright> Lam x M : tsubst (\<theta>\<^sub>1 \<circ>\<^sub>s \<theta>\<^sub>2) (tsubst \<sigma> C)"
    using S(2) vE to v1 v2 As1 As2 \<alpha>As IH eq by (rule Lam_sound)
  then show ?case unfolding \<theta> by (simp only: esubst_scomp tsubst_scomp)
next
  case (LamQ E x As \<alpha> V \<beta> \<rho> M \<theta>\<^sub>1 V\<^sub>1 C r)
  have q: "Inr (erow E) \<in> fset As" using LamQ.hyps(3) by simp
  note I = LamQ_inv[OF LamQ.prems(1) LamQ.hyps(1) q LamQ.hyps(4-8)]
  let ?As' = "finsert (Inr \<rho>) (As |-| {|Inr (erow E)|})"
  let ?E' = "\<lbrace>x : TVar \<alpha>\<rbrace> Env (ebinds E) \<rho>"
  let ?W = "finsert (Inl \<alpha>) (finsert (Inl \<beta>) (finsert (Inr \<rho>) V))"
  have r1: "infer_res ?As' ?E' (TVar \<beta>) ?W \<theta>\<^sub>1 V\<^sub>1" using LamQ.hyps(9) I(1) refl by (rule infer_res_Some)
  from LamQ.prems(2) obtain \<theta>\<^sub>2 where r: "r = Some (\<theta>\<^sub>2, V')" and \<theta>: "\<theta> = \<theta>\<^sub>1 \<circ>\<^sub>s \<theta>\<^sub>2"
    by (rule map_option_scompE)
  have u: "unify (tsubst \<theta>\<^sub>1 C) (tsubst \<theta>\<^sub>1 (TVar \<alpha> \<rightarrow> TVar \<beta>)) V\<^sub>1 (Some (\<theta>\<^sub>2, V'))"
    using LamQ.hyps(10) r by simp
  have vf: "valid_ty (tsubst \<theta>\<^sub>1 C)" "valid_ty (tsubst \<theta>\<^sub>1 (TVar \<alpha> \<rightarrow> TVar \<beta>))"
    "ftv (tsubst \<theta>\<^sub>1 C) \<union> ftv (tsubst \<theta>\<^sub>1 (TVar \<alpha> \<rightarrow> TVar \<beta>)) \<subseteq> fset V\<^sub>1"
    using I(3)[OF r1] by blast+
  have ru: "res_on (ftv (tsubst \<theta>\<^sub>1 C) \<union> ftv (tsubst \<theta>\<^sub>1 (TVar \<alpha> \<rightarrow> TVar \<beta>))) V\<^sub>1 \<theta>\<^sub>2 V'"
    using vf u by (rule unify_res_on)
  have As1: "\<forall>v \<in> fset As. v \<notin> svar \<theta>\<^sub>1" using r1 by (rule I(2))
  have As'1: "\<forall>v \<in> fset ?As'. v \<notin> svar \<theta>\<^sub>1" using r1 I(1) by (rule infer_res_As)
  have \<rho>1: "Inr \<rho> \<notin> svar \<theta>\<^sub>1" using As'1 by simp
  have AsV: "fset As \<subseteq> fset V" and AsC: "\<forall>v \<in> fset As. v \<notin> ftv C" and CV: "ftv C \<subseteq> fset V"
    and vE: "valid_env E" and to: "tail_only (sforall_set As E)" and EV: "ftv_env E \<subseteq> fset V"
    using LamQ.prems(1) by (simp_all add: infer_inv_def)
  have WV1: "fset ?W \<subseteq> fset V\<^sub>1" using r1 by (simp add: infer_res_def res_on_def)
  have \<alpha>As: "Inl \<alpha> \<notin> fset As" and \<beta>As: "Inl \<beta> \<notin> fset As" and \<rho>As: "Inr \<rho> \<notin> fset As"
    using LamQ.hyps(4,5,7) AsV by auto
  have s2: "svar \<theta>\<^sub>2 \<subseteq> (ftv (tsubst \<theta>\<^sub>1 C) \<union> ftv (tsubst \<theta>\<^sub>1 (TVar \<alpha> \<rightarrow> TVar \<beta>))) \<union> (fset V' - fset V\<^sub>1)"
    using ru by (simp add: res_on_def)
  have fC: "ftv (tsubst \<theta>\<^sub>1 C) \<subseteq> ftv C \<union> svar \<theta>\<^sub>1" by (rule ftv_tsubst_svar)
  have fab: "ftv (tsubst \<theta>\<^sub>1 (TVar \<alpha> \<rightarrow> TVar \<beta>)) \<subseteq> ftv (TVar \<alpha> \<rightarrow> TVar \<beta>) \<union> svar \<theta>\<^sub>1"
    by (rule ftv_tsubst_svar)
  have As2: "\<forall>v \<in> fset As. v \<notin> svar \<theta>\<^sub>2"
  proof
    fix v
    assume vAs: "v \<in> fset As"
    have "v \<in> fset V\<^sub>1" using vAs AsV WV1 by auto
    moreover have "v \<notin> ftv C" "v \<notin> svar \<theta>\<^sub>1" "v \<noteq> Inl \<alpha>" "v \<noteq> Inl \<beta>"
      using vAs AsC As1 \<alpha>As \<beta>As by auto
    ultimately show "v \<notin> svar \<theta>\<^sub>2" using s2 fC fab by auto
  qed
  have \<rho>2: "Inr \<rho> \<notin> svar \<theta>\<^sub>2"
  proof -
    have "Inr \<rho> \<in> fset V\<^sub>1" using WV1 by auto
    moreover have "Inr \<rho> \<notin> ftv C" using CV LamQ.hyps(7) by auto
    ultimately show ?thesis using s2 fC fab \<rho>1 by auto
  qed
  have As'2: "\<forall>v \<in> fset ?As'. v \<notin> svar \<theta>\<^sub>2" using As2 \<rho>2 by auto
  have v1: "valid_subst \<theta>\<^sub>1" using r1 by (simp add: infer_res_def res_on_def)
  have v2: "valid_subst \<theta>\<^sub>2" using ru by (simp add: res_on_def)
  have IH: "sforall_set ?As' (esubst \<theta>\<^sub>1 ?E') \<triangleright> M : tsubst \<theta>\<^sub>1 (TVar \<beta>)"
    using LamQ.IH[OF I(1) refl] .
  have e2: "ssubst_env \<theta>\<^sub>2 (sforall_set ?As' (esubst \<theta>\<^sub>1 ?E')) = sforall_set ?As' (esubst \<theta>\<^sub>2 (esubst \<theta>\<^sub>1 ?E'))"
    using As'2 by (rule ssubst_sforall_set)
  from Lemma_8[OF IH v2]
  have M: "sforall_set ?As' (esubst (\<theta>\<^sub>1 \<circ>\<^sub>s \<theta>\<^sub>2) ?E') \<triangleright> M : tsubst (\<theta>\<^sub>1 \<circ>\<^sub>s \<theta>\<^sub>2) (TVar \<beta>)"
    by (simp only: e2 esubst_scomp tsubst_scomp)
  have eq: "tsubst (\<theta>\<^sub>1 \<circ>\<^sub>s \<theta>\<^sub>2) C = tsubst (\<theta>\<^sub>1 \<circ>\<^sub>s \<theta>\<^sub>2) (TVar \<alpha> \<rightarrow> TVar \<beta>)"
    using Theorem_4(1)[OF u] by (simp only: tsubst_scomp)
  have v12: "valid_subst (\<theta>\<^sub>1 \<circ>\<^sub>s \<theta>\<^sub>2)" using v1 v2 by (rule valid_scomp)
  have As12: "\<forall>v \<in> fset As. v \<notin> svar (\<theta>\<^sub>1 \<circ>\<^sub>s \<theta>\<^sub>2)" using As1 As2 by (rule svar_scomp_As)
  have \<rho>12: "Inr \<rho> \<notin> svar (\<theta>\<^sub>1 \<circ>\<^sub>s \<theta>\<^sub>2)" using \<rho>1 \<rho>2 svar_scomp[of \<theta>\<^sub>1 \<theta>\<^sub>2] by blast
  have \<rho>E: "Inr \<rho> \<notin> ftv_env E" using EV LamQ.hyps(7) by auto
  show ?case unfolding \<theta>
    using LamQ.hyps(1) LamQ.hyps(2) q vE to \<rho>E \<rho>As LamQ.hyps(8) v12 As12 \<rho>12 \<alpha>As M eq
    by (rule LamQ_sound)
next
  case (Id As V h E A r)
  have der: "infer As E Id A V r" using Id.hyps by (rule infer.Id)
  have res: "infer_res As E A V \<theta> V'" using der Id.prems by (rule infer_res_Some)
  have As: "\<forall>v \<in> fset As. v \<notin> svar \<theta>" using res Id.prems(1) by (rule infer_res_As)
  have v: "valid_subst \<theta>" using res by (simp add: infer_res_def res_on_def)
  have vE: "valid_env E" and to: "tail_only (sforall_set As E)"
    using Id.prems(1) by (simp_all add: infer_inv_def)
  have ok: "\<forall>v \<in> fset As. gen_name_ok v (h v)" using Id.hyps(1) by (simp add: fresh_ren_def)
  have u: "unify (TEnv (esubst (rsubst As h) E)) A (V |\<union>| h |`| As) (Some (\<theta>, V'))"
    using Id.hyps(2) Id.prems(2) by simp
  have "TEnv (esubst \<theta> (esubst (rsubst As h) E)) = tsubst \<theta> A"
    using Theorem_4(1)[OF u] by simp
  then have eq: "tsubst \<theta> A = TEnv (sinst_env (rsubst As h \<circ>\<^sub>s \<theta>) (sforall_set As (esubst \<theta> E)))"
    by (simp only: rename_inst[OF As sdom_rsubst[OF ok]])
  have vs: "valid_senv (sforall_set As (esubst \<theta> E))" using v vE by (simp add: valid_esubst)
  have to': "tail_only (sforall_set As (esubst \<theta> E))" using to As by (rule tail_only_sforall_set_esubst)
  have vf: "valid_inst (rsubst As h \<circ>\<^sub>s \<theta>)" by (rule valid_subst_inst[OF valid_scomp[OF valid_rsubst[OF ok] v]])
  have "sforall_set As (esubst \<theta> E) \<triangleright> Id :
      TEnv (sinst_env (rsubst As h \<circ>\<^sub>s \<theta>) (sforall_set As (esubst \<theta> E)))"
    using vs to' vf by (rule sdtyping.Id)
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
  have inv1: "infer_inv As E (TEnv (Env fmempty \<rho>)) (finsert (Inr \<rho>) V)" by (rule I(1))
  have As1: "\<forall>v \<in> fset As. v \<notin> svar \<theta>\<^sub>1" using r1 inv1 by (rule infer_res_As)
  have Bs2: "\<forall>w \<in> fset ?Bs. w \<notin> svar \<theta>\<^sub>2" using r2 inv2 by (rule infer_res_As)
  have As2: "\<forall>v \<in> fset As. v \<notin> svar \<theta>\<^sub>2"
  proof
    fix v
    assume vAs: "v \<in> fset As"
    have s2: "svar \<theta>\<^sub>2 \<subseteq> (ftv_env (snd \<theta>\<^sub>1 \<rho>) - fset ?Bs) \<union> ftv (tsubst \<theta>\<^sub>1 B) \<union> (fset V' - fset V\<^sub>1)"
      using r2 by (simp add: infer_res_def res_on_def)
    have "ftv_env (snd \<theta>\<^sub>1 \<rho>) \<subseteq> insert (Inr \<rho>) (svar \<theta>\<^sub>1)" by (rule ftv_snd_svar)
    moreover have "ftv (tsubst \<theta>\<^sub>1 B) \<subseteq> ftv B \<union> svar \<theta>\<^sub>1" by (rule ftv_tsubst_svar)
    moreover have "v \<notin> ftv B" and "v \<in> fset V" using Comp.prems(1) vAs by (auto simp: infer_inv_def)
    moreover have "fset V \<subseteq> fset V\<^sub>1" using r1 by (auto simp: infer_res_def res_on_def)
    moreover have "v \<noteq> Inr \<rho>" using Comp.hyps(1) \<open>v \<in> fset V\<close> by auto
    ultimately show "v \<notin> svar \<theta>\<^sub>2" using s2 As1 vAs by blast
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
  let ?F1 = "ftv_env (esubst \<theta>\<^sub>1 E) - fset As"
  have sub: "fset ?Bs \<subseteq> clos_vars ?H ?F"
  proof
    fix w
    assume w: "w \<in> fset ?Bs"
    then have wQ: "w \<in> clos_vars (snd \<theta>\<^sub>1 \<rho>) ?F1" by (simp only: fset_comp_qvars)
    have w2: "w \<notin> svar \<theta>\<^sub>2" using Bs2 w by blast
    have wF1: "w \<notin> ?F1" using wQ by (simp add: clos_vars_def)
    have wF: "w \<notin> ?F"
    proof
      assume "w \<in> ?F"
      then have wE: "w \<in> ftv_env (esubst \<theta>\<^sub>2 (esubst \<theta>\<^sub>1 E))" and wAs: "w \<notin> fset As"
        by (simp_all add: Ftv_sforall_set)
      from wE obtain u where u: "u \<in> ftv_env (esubst \<theta>\<^sub>1 E)" and wu: "w \<in> ftv (vimg \<theta>\<^sub>2 u)"
        using ftv_esubst by blast
      show False
      proof (cases "u \<in> sdom \<theta>\<^sub>2")
        case True
        then have "ftv (vimg \<theta>\<^sub>2 u) \<subseteq> svar \<theta>\<^sub>2" by (rule ftv_vimg_subset_svar)
        with wu w2 show False by blast
      next
        case False
        then have "vimg \<theta>\<^sub>2 u = var_ty u" by (simp add: in_sdom_vimg)
        with wu have "w = u" by simp
        with u wAs wF1 show False by simp
      qed
    qed
    have vH: "valid_env (snd \<theta>\<^sub>1 \<rho>)" using v1 by (rule valid_substD(2))
    show "w \<in> clos_vars ?H ?F" using v2 vH wQ w2 wF by (rule clos_vars_esubst)
  qed
  have "closure ?H ?F = sforall_set (Abs_fset (clos_vars ?H ?F)) ?H" by (rule closure_sforall_set)
  moreover have "sforall_set (Abs_fset (clos_vars ?H ?F)) ?H \<preceq>\<^sub>e sforall_set ?Bs ?H"
    by (rule sforall_set_mono) (use sub in \<open>simp add: Abs_fset_inverse\<close>)
  ultimately have le: "closure ?H ?F \<preceq>\<^sub>e sforall_set ?Bs ?H" by simp
  have vcl: "valid_senv (closure ?H ?F)" using v1 v2 by (simp add: valid_esubst valid_substD(2))
  have tcl: "tail_only (closure ?H ?F)" by (rule tail_only_closure)
  have "closure ?H ?F \<triangleright> M : tsubst \<theta>\<^sub>2 (tsubst \<theta>\<^sub>1 B)" using IH2 le vcl tcl by (rule Lemma_3)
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
  have As1: "\<forall>v \<in> fset As. v \<notin> svar \<theta>\<^sub>1" using r1 I(1) by (rule infer_res_As)
  have As2: "\<forall>v \<in> fset As. v \<notin> svar \<theta>\<^sub>2" using r2 I(2)[OF r1] by (rule infer_res_As)
  have v1: "valid_subst \<theta>\<^sub>1" using r1 by (simp add: infer_res_def res_on_def)
  have v2: "valid_subst \<theta>\<^sub>2" using r2 by (simp add: infer_res_def res_on_def)
  have v3: "valid_subst \<theta>\<^sub>3" using ru by (simp add: res_on_def)
  have As3: "\<forall>v \<in> fset As. v \<notin> svar \<theta>\<^sub>3"
  proof (rule res_on_As[OF ru])
    have AsV: "fset As \<subseteq> fset V" and AsA: "\<forall>v \<in> fset As. v \<notin> ftv A"
      using Extn.prems(1) by (simp_all add: infer_inv_def)
    have "fset V \<subseteq> fset V\<^sub>1" and "fset V\<^sub>1 \<subseteq> fset V\<^sub>2" using r1 r2 by (auto simp: infer_res_def res_on_def)
    with AsV show "fset As \<subseteq> fset V\<^sub>2" by blast
    have \<alpha>As: "Inl \<alpha> \<notin> fset As" and \<rho>As: "Inr \<rho> \<notin> fset As" using Extn.hyps(1,4) AsV by auto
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
    show "\<forall>v \<in> fset As. v \<notin> ftv (tsubst \<theta>\<^sub>2 (tsubst \<theta>\<^sub>1 A)) \<union>
        ftv (TEnv (\<lbrace>x : tsubst \<theta>\<^sub>2 (fst \<theta>\<^sub>1 \<alpha>)\<rbrace> snd \<theta>\<^sub>2 \<rho>))"
    proof (intro ballI notI)
      fix v
      assume v: "v \<in> fset As"
        and vin: "v \<in> ftv (tsubst \<theta>\<^sub>2 (tsubst \<theta>\<^sub>1 A)) \<union>
          ftv (TEnv (\<lbrace>x : tsubst \<theta>\<^sub>2 (fst \<theta>\<^sub>1 \<alpha>)\<rbrace> snd \<theta>\<^sub>2 \<rho>))"
      from sub3 vin have "v \<in> ftv A \<union> svar \<theta>\<^sub>1 \<union> svar \<theta>\<^sub>2 \<union> {Inl \<alpha>, Inr \<rho>}" by (rule subsetD)
      with v As1 As2 AsA \<alpha>As \<rho>As show False by auto
    qed
  qed
  have IH1: "sforall_set As (esubst \<theta>\<^sub>1 E) \<triangleright> M : tsubst \<theta>\<^sub>1 (TVar \<alpha>)"
    using Extn.IH(1)[OF I(1) refl] .
  have IH2: "sforall_set As (esubst \<theta>\<^sub>2 (esubst \<theta>\<^sub>1 E)) \<triangleright> N : tsubst \<theta>\<^sub>2 ?G"
    using Extn.IH(2)[OF I(2)[OF r1] refl] .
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

text \<open>Theorem 8 (note H19) follows from Theorem 7 and Lemma 4, with the closure of
  Definition 19 as revised (note H9).\<close>

theorem Theorem_8:
  assumes "infer As E M A V (Some (\<theta>, V'))" and "infer_inv As E A V"
  shows "dist (ssubst_env \<theta> (sforall_set As E)) \<turnstile> M : ug (smono (tsubst \<theta> A))"
  using Theorem_7[OF assms] by (rule Lemma_4)


subsection \<open>Theorem 9: facts\<close>

text \<open>In part 2, Theorem 9 holds for all terms (note H20).  The proof follows the paper: the
  given typing gives a unifier or a substitution for the recursive calls, and the substitution
  \<open>\<mu>\<close> of the conclusion is built from those of the calls.  The variables quantified in \<open>E\<close> may
  occur in the intermediate types of the rules App, Comp and Extn; they are first renamed to
  fresh ones by Lemma 8 (note G39 of part 1).  In the case \<open>M \<circ> N\<close> and in the case \<open>\<lambda>x.M'\<close> with a
  quantified tail, the fresh variables of the algorithm may also occur in the images of \<open>\<tau>\<close>;
  the variables of these images are first swapped with fresh ones, and swapped back at the
  end (the paper: "we may assume that var(\<tau>) is disjoint from \<V>").\<close>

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

text \<open>Updating a substitution at finitely many general type variables.\<close>

lemma valid_subst_fst:
  assumes "valid_subst \<theta>" and "\<And>\<beta>. \<beta> \<in> S \<Longrightarrow> valid_ty (g \<beta>)" and "finite S"
    and "\<And>\<beta>. \<beta> \<notin> S \<Longrightarrow> g \<beta> = fst \<theta> \<beta>"
  shows "valid_subst (g, snd \<theta>)"
proof -
  have vg: "valid_ty (g \<beta>)" for \<beta>
    using assms(2)[of \<beta>] assms(4)[of \<beta>] valid_substD(1)[OF assms(1), of \<beta>] by (cases "\<beta> \<in> S") simp_all
  have "sdom (g, snd \<theta>) \<subseteq> sdom \<theta> \<union> Inl ` S"
  proof
    fix v
    assume v: "v \<in> sdom (g, snd \<theta>)"
    show "v \<in> sdom \<theta> \<union> Inl ` S"
    proof (cases v)
      case (Inl \<beta>)
      show ?thesis
      proof (cases "\<beta> \<in> S")
        case True
        then show ?thesis using Inl by blast
      next
        case False
        then have "g \<beta> = fst \<theta> \<beta>" by (rule assms(4))
        then show ?thesis using v Inl by (auto simp: sdom_def)
      qed
    next
      case (Inr \<rho>)
      then show ?thesis using v by (auto simp: sdom_def)
    qed
  qed
  moreover have "finite (sdom \<theta> \<union> Inl ` S)" using assms(1,3) by (simp add: valid_substD(5))
  ultimately have "finite (sdom (g, snd \<theta>))" by (rule finite_subset)
  then show ?thesis using vg assms(1) by (simp add: valid_subst_def)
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
    and A\<tau>: "\<forall>v \<in> X. \<forall>u \<in> fset As. u \<notin> ftv (vimg \<tau> v)"
    and A\<theta>: "\<forall>v \<in> X. \<forall>u \<in> fset As. u \<notin> ftv (vimg \<theta> v)"
  obtains \<mu>' where "valid_subst \<mu>'" and "\<forall>v \<in> X. vimg \<tau> v = tsubst \<mu>' (vimg \<theta> v)"
    and "\<forall>u \<in> fset As. u \<notin> svar \<mu>'"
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
  have s: "\<forall>u \<in> fset As. u \<notin> svar ?\<mu>'"
  proof (intro ballI notI)
    fix u
    assume u: "u \<in> fset As" and us: "u \<in> svar ?\<mu>'"
    then obtain w where w: "w \<in> sdom ?\<mu>'" and uw: "u = w \<or> u \<in> ftv (vimg ?\<mu>' w)"
      by (auto simp: svar_def)
    have wY: "w \<in> ?Y" using w by (simp add: sdom_srestrict)
    then obtain v where vX: "v \<in> X" and wv: "w \<in> ftv (vimg \<theta> v)" by blast
    show False
    proof (cases "u = w")
      case True
      with wv A\<theta> vX u show False by blast
    next
      case False
      with uw wY have u\<mu>: "u \<in> ftv (vimg \<mu> w)" by (simp add: vimg_srestrict)
      have "ftv (vimg \<mu> w) \<subseteq> ftv (tsubst \<mu> (vimg \<theta> v))"
        using v\<mu> valid_vimg[OF v\<theta>] wv by (rule ftv_vimg_tsubst)
      moreover have "tsubst \<mu> (vimg \<theta> v) = vimg \<tau> v" using mg vX by simp
      ultimately show False using u\<mu> A\<tau> vX u by auto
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

text \<open>The renaming of the quantified variables to fresh ones (for the intermediate types).\<close>

lemma gen_name_ok_ren_var [simp]: "gen_name_ok v (ren_var X v)"
  by (cases v) (simp_all add: ren_var_def)

lemma As_renaming:
  obtains \<psi> where "valid_subst \<psi>"
    and "\<forall>\<epsilon>. fset As \<inter> Ftv_env \<epsilon> = {} \<longrightarrow> ssubst_env \<psi> \<epsilon> = \<epsilon>"
    and "\<forall>U. (\<forall>u \<in> fset As. u \<notin> ftv U) \<longrightarrow> tsubst \<psi> U = U"
    and "\<forall>C. \<forall>u \<in> fset As. u \<notin> ftv (tsubst \<psi> C)"
    and "\<forall>u. u \<notin> fset As \<longrightarrow> vimg \<psi> u = var_ty u"
proof -
  let ?h = "ren_var (fset As)"
  have ok: "\<forall>v \<in> fset As. gen_name_ok v (?h v)" by simp
  let ?\<psi> = "rsubst As ?h"
  have v: "valid_subst ?\<psi>" by (rule valid_rsubst[OF ok])
  have sd: "sdom ?\<psi> \<subseteq> fset As" by (rule sdom_rsubst[OF ok])
  have e: "ssubst_env ?\<psi> \<epsilon> = \<epsilon>" if "fset As \<inter> Ftv_env \<epsilon> = {}" for \<epsilon>
    by (rule ssubst_env_idle) (use that sd in blast)
  have u: "tsubst ?\<psi> U = U" if "\<forall>u \<in> fset As. u \<notin> ftv U" for U
    by (rule tsubst_idle) (use that sd in blast)
  have c: "\<forall>u \<in> fset As. u \<notin> ftv (tsubst ?\<psi> C)" for C
  proof
    fix u
    assume u: "u \<in> fset As"
    have "?h w \<notin> fset As" for w using ren_var_notin[of "fset As" w] by simp
    then show "u \<notin> ftv (tsubst ?\<psi> C)" using ftv_rsubst(1)[OF ok, of C] u by blast
  qed
  have i: "vimg ?\<psi> u = var_ty u" if "u \<notin> fset As" for u
    using that by (simp add: vimg_rsubst[OF ok])
  from v e u c i show ?thesis using that by blast
qed

text \<open>A substitution that agrees with \<open>\<tau>\<close> on the used variables and maps each renamed quantified
  variable \<open>\<nu>'\<^sub>i\<close> to the image of \<open>\<nu>\<^sub>i\<close> under an instantiation \<open>\<phi>\<close> takes \<open>E[\<nu>\<^sub>i := \<nu>'\<^sub>i]\<close> to the
  instance of \<open>(\<forall>\<nu>\<^sub>1\<dots>\<forall>\<nu>\<^sub>n.E)\<tau>\<close> by \<open>\<phi>\<close>.\<close>

lemma rename_unifier_esubst:
  assumes As\<tau>: "\<forall>v \<in> fset As. v \<notin> svar \<tau>" and ok: "\<forall>v \<in> fset As. gen_name_ok v (h v)"
    and EV: "ftv_env E \<subseteq> fset V"
    and g: "\<forall>v \<in> fset As. vimg \<tau>' (h v) = vimg \<phi> v" and agree: "\<forall>v \<in> fset V. vimg \<tau>' v = vimg \<tau> v"
  shows "esubst \<tau>' (esubst (rsubst As h) E) = sinst_env \<phi> (sforall_set As (esubst \<tau> E))"
proof -
  let ?q = "rsubst As h"
  have "esubst \<tau>' (esubst ?q E) = esubst (?q \<circ>\<^sub>s \<tau>') E" by (simp add: esubst_scomp)
  also have "\<dots> = esubst (\<tau> \<circ>\<^sub>s srestrict \<phi> (fset As)) E"
  proof (rule sagree_esubst, intro ballI)
    fix v
    assume vE: "v \<in> ftv_env E"
    then have vV: "v \<in> fset V" using EV by blast
    show "vimg (?q \<circ>\<^sub>s \<tau>') v = vimg (\<tau> \<circ>\<^sub>s srestrict \<phi> (fset As)) v"
    proof (cases "v \<in> fset As")
      case True
      then have "v \<notin> sdom \<tau>" using As\<tau> sdom_subset_svar by blast
      then have "vimg \<tau> v = var_ty v" by (simp add: in_sdom_vimg)
      then show ?thesis using True g by (simp add: vimg_rsubst[OF ok] vimg_srestrict)
    next
      case False
      have "sdom (srestrict \<phi> (fset As)) \<inter> ftv (vimg \<tau> v) = {}"
        using ftv_vimg_svar[of \<tau> v] As\<tau> False by (auto simp: sdom_srestrict)
      then have "tsubst (srestrict \<phi> (fset As)) (vimg \<tau> v) = vimg \<tau> v" by (rule tsubst_idle)
      moreover have "vimg \<tau>' v = vimg \<tau> v" using agree vV by blast
      ultimately show ?thesis using False by (simp add: vimg_rsubst[OF ok])
    qed
  qed
  also have "\<dots> = sinst_env \<phi> (sforall_set As (esubst \<tau> E))"
    by (simp add: esubst_scomp sinst_env_sforall_set)
  finally show ?thesis .
qed

text \<open>The swap of a finite set \<open>S\<close> of variables with fresh ones outside a finite set \<open>Z\<close>: an
  involutive substitution (\<open>swap_subst\<close>).  It moves the variables of \<open>S\<close> out of \<open>Z\<close> and keeps the
  other variables of \<open>Z\<close>.\<close>

lemma swap_subst:
  assumes Z: "finite Z"
  obtains \<pi> where "valid_subst \<pi>" and "\<pi> \<circ>\<^sub>s \<pi> = id_subst"
    and "\<forall>w \<in> fset S. \<exists>w'. vimg \<pi> w = var_ty w' \<and> w' \<notin> Z \<union> fset S"
    and "\<forall>w \<in> Z. w \<notin> fset S \<longrightarrow> vimg \<pi> w = var_ty w"
    and "svar \<pi> \<subseteq> fset S \<union> - (Z \<union> fset S)"
proof -
  define X where "X = Z \<union> fset S"
  have finX: "finite X" using Z by (simp add: X_def)
  define f where "f = ren_var X"
  have fX: "f w \<notin> X" for w using ren_var_notin[OF finX] by (simp add: f_def)
  have injf: "inj f" unfolding f_def by (rule inj_ren_var)
  have okf: "gen_name_ok w (f w)" for w by (simp add: f_def)
  define p where "p w = (if w \<in> fset S then f w else if w \<in> f ` fset S then inv_into (fset S) f w else w)" for w
  define T where "T = S |\<union>| f |`| S"
  have pS: "p w = f w" if "w \<in> fset S" for w using that by (simp add: p_def)
  have fS: "f w \<notin> fset S" for w using fX by (auto simp: X_def)
  have pfS: "p (f w) = w" if "w \<in> fset S" for w
  proof -
    have "inv_into (fset S) f (f w) = w" using that inj_on_subset[OF injf] by simp
    then show ?thesis using fS[of w] that by (auto simp: p_def)
  qed
  have pout: "p w = w" if "w \<notin> fset T" for w using that by (auto simp: p_def T_def)
  have okp: "gen_name_ok w (p w)" for w
  proof (cases "w \<in> fset S")
    case True
    then show ?thesis using okf by (simp add: pS)
  next
    case wS: False
    show ?thesis
    proof (cases "w \<in> f ` fset S")
      case True
      then obtain u where u: "u \<in> fset S" and wu: "w = f u" by blast
      have "p w = u" using pfS[OF u] wu by simp
      then show ?thesis using okf[of u] wu by (simp add: gen_name_ok_sym)
    next
      case False
      with wS show ?thesis by (simp add: p_def)
    qed
  qed
  have pp: "p (p w) = w" for w
  proof (cases "w \<in> fset S")
    case True
    then show ?thesis by (simp add: pS pfS)
  next
    case wS: False
    show ?thesis
    proof (cases "w \<in> f ` fset S")
      case True
      then obtain u where u: "u \<in> fset S" and wu: "w = f u" by blast
      have "p w = u" using pfS[OF u] wu by simp
      then show ?thesis using pS[OF u] wu by simp
    next
      case False
      with wS show ?thesis by (simp add: p_def)
    qed
  qed
  have pT: "p w \<in> fset T" if "w \<in> fset T" for w
    using that pS pfS by (auto simp: T_def)
  have okT: "\<forall>w \<in> fset T. gen_name_ok w (p w)" using okp by blast
  let ?\<pi> = "rsubst T p"
  have vi: "vimg ?\<pi> w = var_ty (p w)" for w
    using pout[of w] by (simp add: vimg_rsubst[OF okT])
  show ?thesis
  proof (rule that)
    show "valid_subst ?\<pi>" by (rule valid_rsubst[OF okT])
    show "?\<pi> \<circ>\<^sub>s ?\<pi> = id_subst" by (rule subst_eqI) (simp add: vi pp)
    show "\<forall>w \<in> fset S. \<exists>w'. vimg ?\<pi> w = var_ty w' \<and> w' \<notin> Z \<union> fset S"
      using fX by (auto simp: vi pS X_def)
    show "\<forall>w \<in> Z. w \<notin> fset S \<longrightarrow> vimg ?\<pi> w = var_ty w"
    proof (intro ballI impI)
      fix w
      assume wZ: "w \<in> Z" and wS: "w \<notin> fset S"
      have "w \<notin> f ` fset S" using wZ fX by (auto simp: X_def)
      then show "vimg ?\<pi> w = var_ty w" using wS by (simp add: vi p_def)
    qed
    show "svar ?\<pi> \<subseteq> fset S \<union> - (Z \<union> fset S)"
    proof -
      have sd: "sdom ?\<pi> \<subseteq> fset T" by (rule sdom_rsubst[OF okT])
      have "ftv (vimg ?\<pi> w) \<subseteq> fset T" if "w \<in> fset T" for w using pT[OF that] by (simp add: vi)
      then have "svar ?\<pi> \<subseteq> fset T" using sd by (auto simp: svar_def)
      moreover have "fset T \<subseteq> fset S \<union> - (Z \<union> fset S)" using fX by (auto simp: T_def X_def)
      ultimately show ?thesis by blast
    qed
  qed
qed

text \<open>A swap moves the variables of a type out of \<open>Y\<close> if it moves those in \<open>Y\<close>.\<close>

lemma swap_ftv_out:
  assumes out: "\<forall>w \<in> fset S. \<exists>w'. vimg \<pi> w = var_ty w' \<and> w' \<notin> Z \<union> fset S"
    and keep: "\<forall>w \<in> Z. w \<notin> fset S \<longrightarrow> vimg \<pi> w = var_ty w"
    and QZ: "Q \<subseteq> Z" and YZ: "Y \<subseteq> Z" and QY: "Q \<inter> Y \<subseteq> fset S"
  shows "ftv T \<subseteq> Q \<Longrightarrow> ftv (tsubst \<pi> T) \<inter> Y = {}"
    and "ftv_env E \<subseteq> Q \<Longrightarrow> ftv_env (esubst \<pi> E) \<inter> Y = {}"
proof -
  have img: "ftv (vimg \<pi> w) \<inter> Y = {}" if "w \<in> Q" for w
  proof (cases "w \<in> fset S")
    case True
    then obtain w' where "vimg \<pi> w = var_ty w'" and "w' \<notin> Z \<union> fset S" using out by blast
    then show ?thesis using YZ by auto
  next
    case False
    then have "vimg \<pi> w = var_ty w" using that QZ keep by blast
    moreover have "w \<notin> Y" using that False QY by blast
    ultimately show ?thesis by simp
  qed
  show "ftv (tsubst \<pi> T) \<inter> Y = {}" if "ftv T \<subseteq> Q"
    using ftv_tsubst[of \<pi> T] img that by blast
  show "ftv_env (esubst \<pi> E) \<inter> Y = {}" if "ftv_env E \<subseteq> Q"
    using ftv_esubst[of \<pi> E] img that by blast
qed

lemma swap_involutive:
  assumes "\<pi> \<circ>\<^sub>s \<pi> = id_subst"
  shows "tsubst \<pi> (tsubst \<pi> T) = T" and "esubst \<pi> (esubst \<pi> E) = E"
proof -
  show "tsubst \<pi> (tsubst \<pi> T) = T" using tsubst_scomp[of \<pi> \<pi> T] assms by simp
  show "esubst \<pi> (esubst \<pi> E) = E" using esubst_scomp[of \<pi> \<pi> E] assms by simp
qed

text \<open>Renaming a quantified tail: the instances do not depend on the name of the bound tail,
  if it keeps the prohibited variables and does not occur in the bindings.\<close>

lemma sinsts_env_tail_rename:
  assumes p: "pvar \<rho>\<^sub>b = pvar \<rho>\<^sub>a" and a: "\<forall>s \<in> fmran' n. Inr \<rho>\<^sub>a \<notin> Btv s"
  shows "sinsts_env (SE n (TBnd \<rho>\<^sub>b)) \<subseteq> sinsts_env (SE n (TBnd \<rho>\<^sub>a))"
proof
  fix E
  assume "E \<in> sinsts_env (SE n (TBnd \<rho>\<^sub>b))"
  then obtain \<phi> where \<phi>: "valid_inst \<phi>" and E: "E = sinst_env \<phi> (SE n (TBnd \<rho>\<^sub>b))"
    unfolding sinsts_env_def by blast
  let ?\<phi>' = "inst_upd \<phi> \<rho>\<^sub>a (snd \<phi> \<rho>\<^sub>b)"
  have "tail_inst_ok (pvar \<rho>\<^sub>a) (snd \<phi> \<rho>\<^sub>b)"
    using valid_instD(2-4)[OF \<phi>, of \<rho>\<^sub>b] p by (simp add: tail_inst_ok_def)
  with \<phi> have v': "valid_inst ?\<phi>'" by (rule valid_inst_upd)
  have "fmmap (sinst ?\<phi>') n = fmmap (sinst \<phi>) n"
  proof (rule fmap.map_cong0)
    fix s
    assume "s \<in> fmran' n"
    then have "Inr \<rho>\<^sub>a \<notin> Btv s" using a by blast
    then show "sinst ?\<phi>' s = sinst \<phi> s" by (rule sinst_inst_upd)
  qed
  then have "sinst_env ?\<phi>' (SE n (TBnd \<rho>\<^sub>a)) = E" using E by simp
  with v' show "E \<in> sinsts_env (SE n (TBnd \<rho>\<^sub>a))" unfolding sinsts_env_def by blast
qed

text \<open>Inversion of infer for any result.\<close>

lemma infer_VarE_gen:
  assumes "infer As E (Var x) A V r"
  obtains h \<rho> where "fresh_ren As V h" "Inr \<rho> |\<notin>| V |\<union>| h |`| As" "pvar \<rho> = {|x|}"
    "unify (TEnv (esubst (rsubst As h) E)) (TEnv (\<lbrace>x : A\<rbrace> Env fmempty \<rho>))
      (finsert (Inr \<rho>) (V |\<union>| h |`| As)) r"
proof -
  from assms have "\<exists>h \<rho>. fresh_ren As V h \<and> Inr \<rho> |\<notin>| V |\<union>| h |`| As \<and> pvar \<rho> = {|x|} \<and>
      unify (TEnv (esubst (rsubst As h) E)) (TEnv (\<lbrace>x : A\<rbrace> Env fmempty \<rho>))
        (finsert (Inr \<rho>) (V |\<union>| h |`| As)) r"
    by (cases rule: infer.cases) (auto simp del: split_paired_Ex split_paired_All)
  then show ?thesis using that by blast
qed

lemma infer_IdE_gen:
  assumes "infer As E Id A V r"
  obtains h where "fresh_ren As V h"
    "unify (TEnv (esubst (rsubst As h) E)) A (V |\<union>| h |`| As) r"
proof -
  from assms have "\<exists>h. fresh_ren As V h \<and>
      unify (TEnv (esubst (rsubst As h) E)) A (V |\<union>| h |`| As) r"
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

lemma infer_CompE_gen:
  assumes "infer As E (Comp M N) B V r"
  obtains \<rho> r1 where "Inr \<rho> |\<notin>| V" "pvar \<rho> = {||}"
    "infer As E N (TEnv (Env fmempty \<rho>)) (finsert (Inr \<rho>) V) r1"
    "r1 = None \<longrightarrow> r = None"
    "\<forall>\<theta>\<^sub>1 V\<^sub>1. r1 = Some (\<theta>\<^sub>1, V\<^sub>1) \<longrightarrow> (\<exists>r2. infer (comp_qvars As E \<theta>\<^sub>1 \<rho>) (snd \<theta>\<^sub>1 \<rho>) M (tsubst \<theta>\<^sub>1 B) V\<^sub>1 r2 \<and>
       r = map_option (\<lambda>(\<theta>\<^sub>2, V\<^sub>2). (\<theta>\<^sub>1 \<circ>\<^sub>s \<theta>\<^sub>2, V\<^sub>2)) r2)"
proof -
  from assms have "\<exists>\<rho> r1. Inr \<rho> |\<notin>| V \<and> pvar \<rho> = {||} \<and>
      infer As E N (TEnv (Env fmempty \<rho>)) (finsert (Inr \<rho>) V) r1 \<and>
      (r1 = None \<longrightarrow> r = None) \<and>
      (\<forall>\<theta>\<^sub>1 V\<^sub>1. r1 = Some (\<theta>\<^sub>1, V\<^sub>1) \<longrightarrow> (\<exists>r2. infer (comp_qvars As E \<theta>\<^sub>1 \<rho>) (snd \<theta>\<^sub>1 \<rho>) M (tsubst \<theta>\<^sub>1 B) V\<^sub>1 r2 \<and>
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
    and nq: "Inr (erow E) |\<notin>| As"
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
qed (use xn xp nq in simp_all)

lemma infer_LamE_quant:
  assumes run: "infer As E (Lam x M) C V r" and xn: "elookup E x = None" and xp: "x |\<notin>| pvar (erow E)"
    and q: "Inr (erow E) |\<in>| As"
  obtains \<alpha> \<beta> \<rho> r1 where "Inl \<alpha> |\<notin>| V" "Inl \<beta> |\<notin>| V" "\<alpha> \<noteq> \<beta>"
    "Inr \<rho> |\<notin>| V" "pvar \<rho> = finsert x (pvar (erow E))"
    "infer (finsert (Inr \<rho>) (As |-| {|Inr (erow E)|})) (\<lbrace>x : TVar \<alpha>\<rbrace> Env (ebinds E) \<rho>) M (TVar \<beta>)
      (finsert (Inl \<alpha>) (finsert (Inl \<beta>) (finsert (Inr \<rho>) V))) r1"
    "case r1 of None \<Rightarrow> r = None | Some (\<theta>\<^sub>1, V\<^sub>1) \<Rightarrow> (\<exists>r2.
       unify (tsubst \<theta>\<^sub>1 C) (tsubst \<theta>\<^sub>1 (TVar \<alpha> \<rightarrow> TVar \<beta>)) V\<^sub>1 r2 \<and>
       r = map_option (\<lambda>(\<theta>\<^sub>2, V\<^sub>2). (\<theta>\<^sub>1 \<circ>\<^sub>s \<theta>\<^sub>2, V\<^sub>2)) r2)"
  using run
proof (cases rule: infer.cases)
  case (LamQ \<alpha> \<beta> \<rho> \<theta>\<^sub>1 V\<^sub>1 r2)
  show ?thesis
  proof (rule that[of \<alpha> \<beta> \<rho> "Some (\<theta>\<^sub>1, V\<^sub>1)"])
    show "Inl \<alpha> |\<notin>| V" "Inl \<beta> |\<notin>| V" "\<alpha> \<noteq> \<beta>" "Inr \<rho> |\<notin>| V" "pvar \<rho> = finsert x (pvar (erow E))"
      using LamQ by simp_all
    show "infer (finsert (Inr \<rho>) (As |-| {|Inr (erow E)|})) (\<lbrace>x : TVar \<alpha>\<rbrace> Env (ebinds E) \<rho>) M (TVar \<beta>)
      (finsert (Inl \<alpha>) (finsert (Inl \<beta>) (finsert (Inr \<rho>) V))) (Some (\<theta>\<^sub>1, V\<^sub>1))"
      using LamQ by simp
    have u: "unify (tsubst \<theta>\<^sub>1 C) (tsubst \<theta>\<^sub>1 (TVar \<alpha> \<rightarrow> TVar \<beta>)) V\<^sub>1 r2"
      and rr: "r = map_option (\<lambda>(\<theta>\<^sub>2, V\<^sub>2). (\<theta>\<^sub>1 \<circ>\<^sub>s \<theta>\<^sub>2, V\<^sub>2)) r2"
      using LamQ by simp_all
    show "case Some (\<theta>\<^sub>1, V\<^sub>1) of None \<Rightarrow> r = None | Some (\<theta>\<^sub>1, V\<^sub>1) \<Rightarrow> (\<exists>r2.
       unify (tsubst \<theta>\<^sub>1 C) (tsubst \<theta>\<^sub>1 (TVar \<alpha> \<rightarrow> TVar \<beta>)) V\<^sub>1 r2 \<and>
       r = map_option (\<lambda>(\<theta>\<^sub>2, V\<^sub>2). (\<theta>\<^sub>1 \<circ>\<^sub>s \<theta>\<^sub>2, V\<^sub>2)) r2)"
      using u rr by (simp only: option.case prod.case) blast
  qed
next
  case (LamQ_fail \<alpha> \<beta> \<rho>)
  show ?thesis
  proof (rule that[of \<alpha> \<beta> \<rho> None])
    show "Inl \<alpha> |\<notin>| V" "Inl \<beta> |\<notin>| V" "\<alpha> \<noteq> \<beta>" "Inr \<rho> |\<notin>| V" "pvar \<rho> = finsert x (pvar (erow E))"
      using LamQ_fail by simp_all
    show "infer (finsert (Inr \<rho>) (As |-| {|Inr (erow E)|})) (\<lbrace>x : TVar \<alpha>\<rbrace> Env (ebinds E) \<rho>) M (TVar \<beta>)
      (finsert (Inl \<alpha>) (finsert (Inl \<beta>) (finsert (Inr \<rho>) V))) None"
      using LamQ_fail by simp
    show "case None of None \<Rightarrow> r = None | Some (\<theta>\<^sub>1, V\<^sub>1) \<Rightarrow> (\<exists>r2.
       unify (tsubst \<theta>\<^sub>1 C) (tsubst \<theta>\<^sub>1 (TVar \<alpha> \<rightarrow> TVar \<beta>)) V\<^sub>1 r2 \<and>
       r = map_option (\<lambda>(\<theta>\<^sub>2, V\<^sub>2). (\<theta>\<^sub>1 \<circ>\<^sub>s \<theta>\<^sub>2, V\<^sub>2)) r2)"
      using LamQ_fail by simp
  qed
qed (use xn xp q in simp_all)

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
  general than the given one on \<open>Ftv(\<forall>\<nu>\<^sub>1\<dots>\<forall>\<nu>\<^sub>n.E) \<union> Ftv(A)\<close>.\<close>

definition complete_for :: "trm \<Rightarrow> bool" where
  "complete_for M \<longleftrightarrow> (\<forall>As E A V \<tau> r. infer_inv As E A V \<longrightarrow> valid_subst \<tau> \<longrightarrow>
     (\<forall>v \<in> fset As. v \<notin> svar \<tau>) \<longrightarrow> sforall_set As (esubst \<tau> E) \<triangleright> M : tsubst \<tau> A \<longrightarrow>
     infer As E M A V r \<longrightarrow>
     (\<exists>\<theta> V' \<mu>. r = Some (\<theta>, V') \<and> valid_subst \<mu> \<and>
        (\<forall>v \<in> (ftv_env E - fset As) \<union> ftv A. vimg \<tau> v = tsubst \<mu> (vimg \<theta> v))))"

lemma complete_forD:
  assumes "complete_for M" and "infer_inv As E A V" and "valid_subst \<tau>"
    and "\<forall>v \<in> fset As. v \<notin> svar \<tau>" and "sforall_set As (esubst \<tau> E) \<triangleright> M : tsubst \<tau> A"
    and "infer As E M A V r"
  obtains \<theta> V' \<mu> where "r = Some (\<theta>, V')" and "valid_subst \<mu>"
    and "\<forall>v \<in> (ftv_env E - fset As) \<union> ftv A. vimg \<tau> v = tsubst \<mu> (vimg \<theta> v)"
  using assms unfolding complete_for_def by blast


text \<open>The case \<open>x\<close> (Theorem 9, case (1); note H20): the unifier is \<open>\<tau>\<close> extended by the instance of
  the quantified variables of both kinds for the renamed ones, and by the rest of the instance
  of \<open>(\<forall>\<nu>\<^sub>1\<dots>\<forall>\<nu>\<^sub>n.E)\<tau>\<close> for \<open>\<rho>\<close>.  If \<open>E\<close> has no \<open>x\<close>-binding and its tail is quantified, the instance
  of the tail binds \<open>x\<close>; the proof is the same.\<close>

lemma sforall_set_SE_edom: "sforall_set As G = SE m t \<Longrightarrow> fmdom m = edom G"
  by (auto simp: sforall_set_SE)

lemma rsubst_inv:
  assumes inj: "inj_on h (fset As)" and ok: "\<forall>v \<in> fset As. gen_name_ok v (h v)"
  shows "\<forall>w \<in> fset (h |`| As). gen_name_ok w (inv_into (fset As) h w)"
    and "\<And>v. v \<in> fset As \<Longrightarrow> vimg (rsubst (h |`| As) (inv_into (fset As) h)) (h v) = var_ty v"
proof -
  show ok': "\<forall>w \<in> fset (h |`| As). gen_name_ok w (inv_into (fset As) h w)"
  proof
    fix w
    assume "w \<in> fset (h |`| As)"
    then obtain v where v: "v \<in> fset As" and w: "w = h v" by auto
    have "inv_into (fset As) h w = v" using inj v w by simp
    then show "gen_name_ok w (inv_into (fset As) h w)" using ok v w by (simp add: gen_name_ok_sym)
  qed
  show "vimg (rsubst (h |`| As) (inv_into (fset As) h)) (h v) = var_ty v" if v: "v \<in> fset As" for v
    using v inj by (simp add: vimg_rsubst[OF ok'])
qed

lemma complete_Var: "complete_for (Var x)"
  unfolding complete_for_def
proof (intro allI impI)
  fix As E A V \<tau> r
  assume inv: "infer_inv As E A V" and v\<tau>: "valid_subst \<tau>" and As\<tau>: "\<forall>v \<in> fset As. v \<notin> svar \<tau>"
    and ty: "sforall_set As (esubst \<tau> E) \<triangleright> Var x : tsubst \<tau> A" and run: "infer As E (Var x) A V r"
  have vE: "valid_env E" and EV: "ftv_env E \<subseteq> fset V" and AV: "ftv A \<subseteq> fset V"
    using inv by (simp_all add: infer_inv_def)
  from run obtain h \<rho> where h: "fresh_ren As V h" and \<rho>: "Inr \<rho> |\<notin>| V |\<union>| h |`| As" "pvar \<rho> = {|x|}"
    and u: "unify (TEnv (esubst (rsubst As h) E)) (TEnv (\<lbrace>x : A\<rbrace> Env fmempty \<rho>))
      (finsert (Inr \<rho>) (V |\<union>| h |`| As)) r"
    by (rule infer_VarE_gen)
  have inj: "inj_on h (fset As)" and ok: "\<forall>v \<in> fset As. gen_name_ok v (h v)"
    and hV: "\<forall>v \<in> fset As. h v |\<notin>| V"
    using h by (simp_all add: fresh_ren_def)
  note UI = Var_unify_inv[OF inv h \<rho>]
  let ?\<epsilon> = "sforall_set As (esubst \<tau> E)"
  from ty obtain \<phi> where \<phi>: "valid_inst \<phi>" and lkx: "elookup (sinst_env \<phi> ?\<epsilon>) x = Some (tsubst \<tau> A)"
    by (auto elim: sdtyping_VarE)
  let ?G = "sinst_env \<phi> ?\<epsilon>"
  let ?F = "env_drop x ?G"
  note RI = rsubst_inv[OF inj ok]
  let ?\<mu>0 = "rsubst (h |`| As) (inv_into (fset As) h) \<circ>\<^sub>s srestrict \<phi> (fset As)"
  have v\<mu>0: "valid_subst ?\<mu>0"
    by (rule valid_scomp[OF valid_rsubst[OF RI(1)] valid_subst_srestrict_inst[OF \<phi>]]) simp
  have \<mu>0h: "vimg ?\<mu>0 (h v) = vimg \<phi> v" if v: "v \<in> fset As" for v
    using RI(2)[OF v] v by (simp add: vimg_srestrict)
  let ?\<tau>1 = "smerge ?\<mu>0 \<tau> (h ` fset As)"
  let ?\<tau>' = "(fst ?\<tau>1, (snd ?\<tau>1)(\<rho> := ?F))"
  have v\<tau>1: "valid_subst ?\<tau>1" using v\<mu>0 v\<tau> by (rule valid_smerge)
  have v\<epsilon>: "valid_senv ?\<epsilon>" using v\<tau> vE by (simp add: valid_esubst)
  have vG: "valid_env ?G" using v\<epsilon> \<phi> by (rule valid_sinst_env)
  have "x |\<in>| edom ?G"
  proof (rule ccontr)
    assume "x |\<notin>| edom ?G"
    then have "elookup ?G x = None" by (simp add: elookup_None_iff)
    with lkx show False by simp
  qed
  with vG have xG: "x |\<in>| pvar (erow ?G)" by (rule edom_pvar)
  have vF: "valid_env ?F" using vG by (rule valid_env_drop)
  have F1: "edom ?F |\<inter>| pvar \<rho> = {||}" by (rule fset_eqI) (use \<rho>(2) in auto)
  have F2: "pvar \<rho> |\<subseteq>| pvar (erow ?F)" using \<rho>(2) xG by auto
  have v': "valid_subst ?\<tau>'" using valid_subst_snd_upd[OF v\<tau>1 vF F1 F2] by simp
  have vi': "vimg ?\<tau>' w = (if w = Inr \<rho> then TEnv ?F else vimg ?\<tau>1 w)" for w by (cases w) auto
  have agree: "\<forall>v \<in> fset V. vimg ?\<tau>' v = vimg \<tau> v"
  proof
    fix v
    assume vV: "v \<in> fset V"
    have "v \<noteq> Inr \<rho>" using \<rho>(1) vV by auto
    moreover have "v \<notin> h ` fset As" using hV vV by auto
    ultimately show "vimg ?\<tau>' v = vimg \<tau> v" by (simp add: vi' vimg_smerge)
  qed
  have g: "\<forall>v \<in> fset As. vimg ?\<tau>' (h v) = vimg \<phi> v"
  proof
    fix v
    assume v: "v \<in> fset As"
    have "h v \<in> fset (h |`| As)" using v by simp
    then have "h v \<noteq> Inr \<rho>" using \<rho>(1) by auto
    then show "vimg ?\<tau>' (h v) = vimg \<phi> v" using v \<mu>0h[OF v] by (simp add: vi' vimg_smerge)
  qed
  have e1: "esubst ?\<tau>' (esubst (rsubst As h) E) = ?G"
    by (rule rename_unifier_esubst[OF As\<tau> ok EV g agree])
  have x\<rho>: "x |\<in>| pvar (erow (Env fmempty \<rho>))" using \<rho>(2) by simp
  have \<tau>'A: "tsubst ?\<tau>' A = tsubst \<tau> A"
    by (rule sagree_tsubst) (use agree AV in blast)
  have "esubst ?\<tau>' (\<lbrace>x : A\<rbrace> Env fmempty \<rho>) = \<lbrace>x : tsubst ?\<tau>' A\<rbrace> esubst ?\<tau>' (Env fmempty \<rho>)"
    using v' x\<rho> by (rule esubst_ext)
  also have "\<dots> = \<lbrace>x : tsubst \<tau> A\<rbrace> ?F" by (simp only: \<tau>'A esubst_var snd_conv fun_upd_same)
  also have "\<dots> = ?G" using lkx by (rule env_ext_drop)
  finally have e2: "esubst ?\<tau>' (\<lbrace>x : A\<rbrace> Env fmempty \<rho>) = ?G" .
  have unif: "ty_unifier ?\<tau>' (TEnv (esubst (rsubst As h) E)) (TEnv (\<lbrace>x : A\<rbrace> Env fmempty \<rho>))"
    unfolding ty_unifier_def tsubst_TEnv e1 e2 using v' by simp
  obtain \<theta> V' where rS: "r = Some (\<theta>, V')"
    and mg: "more_general_on \<theta> ?\<tau>' (fset (finsert (Inr \<rho>) (V |\<union>| h |`| As)))"
    using Theorem_5_on_used[OF UI(1-3) unif u] by blast
  then obtain \<mu> where v\<mu>: "valid_subst \<mu>"
    and eq: "\<forall>v \<in> fset (finsert (Inr \<rho>) (V |\<union>| h |`| As)). vimg ?\<tau>' v = tsubst \<mu> (vimg \<theta> v)"
    unfolding more_general_on_iff by blast
  have "\<forall>v \<in> (ftv_env E - fset As) \<union> ftv A. vimg \<tau> v = tsubst \<mu> (vimg \<theta> v)"
  proof
    fix v
    assume "v \<in> (ftv_env E - fset As) \<union> ftv A"
    then have vV: "v \<in> fset V" using EV AV by blast
    have v0: "v \<in> fset (finsert (Inr \<rho>) (V |\<union>| h |`| As))" using vV by simp
    have "vimg \<tau> v = vimg ?\<tau>' v" using agree vV by simp
    also have "\<dots> = tsubst \<mu> (vimg \<theta> v)" using eq v0 by blast
    finally show "vimg \<tau> v = tsubst \<mu> (vimg \<theta> v)" .
  qed
  with rS v\<mu> show "\<exists>\<theta> V' \<mu>. r = Some (\<theta>, V') \<and> valid_subst \<mu> \<and>
      (\<forall>v \<in> (ftv_env E - fset As) \<union> ftv A. vimg \<tau> v = tsubst \<mu> (vimg \<theta> v))"
    by blast
qed

text \<open>The case \<open>id\<close> (Theorem 9, case (2)).\<close>

lemma complete_Id: "complete_for Id"
  unfolding complete_for_def
proof (intro allI impI)
  fix As E A V \<tau> r
  assume inv: "infer_inv As E A V" and v\<tau>: "valid_subst \<tau>" and As\<tau>: "\<forall>v \<in> fset As. v \<notin> svar \<tau>"
    and ty: "sforall_set As (esubst \<tau> E) \<triangleright> Id : tsubst \<tau> A" and run: "infer As E Id A V r"
  have vE: "valid_env E" and EV: "ftv_env E \<subseteq> fset V" and AV: "ftv A \<subseteq> fset V"
    using inv by (simp_all add: infer_inv_def)
  from run obtain h where h: "fresh_ren As V h"
    and u: "unify (TEnv (esubst (rsubst As h) E)) A (V |\<union>| h |`| As) r"
    by (rule infer_IdE_gen)
  have inj: "inj_on h (fset As)" and ok: "\<forall>v \<in> fset As. gen_name_ok v (h v)"
    and hV: "\<forall>v \<in> fset As. h v |\<notin>| V"
    using h by (simp_all add: fresh_ren_def)
  note UI = Id_unify_inv[OF inv h]
  let ?\<epsilon> = "sforall_set As (esubst \<tau> E)"
  from ty obtain \<phi> where \<phi>: "valid_inst \<phi>" and \<tau>A: "tsubst \<tau> A = TEnv (sinst_env \<phi> ?\<epsilon>)"
    by (auto elim: sdtyping_IdE)
  note RI = rsubst_inv[OF inj ok]
  let ?\<mu>0 = "rsubst (h |`| As) (inv_into (fset As) h) \<circ>\<^sub>s srestrict \<phi> (fset As)"
  have v\<mu>0: "valid_subst ?\<mu>0"
    by (rule valid_scomp[OF valid_rsubst[OF RI(1)] valid_subst_srestrict_inst[OF \<phi>]]) simp
  have \<mu>0h: "vimg ?\<mu>0 (h v) = vimg \<phi> v" if v: "v \<in> fset As" for v
    using RI(2)[OF v] v by (simp add: vimg_srestrict)
  let ?\<tau>' = "smerge ?\<mu>0 \<tau> (h ` fset As)"
  have v': "valid_subst ?\<tau>'" using v\<mu>0 v\<tau> by (rule valid_smerge)
  have agree: "\<forall>v \<in> fset V. vimg ?\<tau>' v = vimg \<tau> v"
  proof
    fix v
    assume vV: "v \<in> fset V"
    have "v \<notin> h ` fset As" using hV vV by auto
    then show "vimg ?\<tau>' v = vimg \<tau> v" by (simp add: vimg_smerge)
  qed
  have g: "\<forall>v \<in> fset As. vimg ?\<tau>' (h v) = vimg \<phi> v"
    using \<mu>0h by (simp add: vimg_smerge)
  have e1: "esubst ?\<tau>' (esubst (rsubst As h) E) = sinst_env \<phi> ?\<epsilon>"
    by (rule rename_unifier_esubst[OF As\<tau> ok EV g agree])
  have \<tau>'A: "tsubst ?\<tau>' A = tsubst \<tau> A"
    by (rule sagree_tsubst) (use agree AV in blast)
  have unif: "ty_unifier ?\<tau>' (TEnv (esubst (rsubst As h) E)) A"
    unfolding ty_unifier_def tsubst_TEnv e1 \<tau>'A \<tau>A using v' by simp
  obtain \<theta> V' where rS: "r = Some (\<theta>, V')"
    and mg: "more_general_on \<theta> ?\<tau>' (fset (V |\<union>| h |`| As))"
    using Theorem_5_on_used[OF UI(1-3) unif u] by blast
  then obtain \<mu> where v\<mu>: "valid_subst \<mu>"
    and eq: "\<forall>v \<in> fset (V |\<union>| h |`| As). vimg ?\<tau>' v = tsubst \<mu> (vimg \<theta> v)"
    unfolding more_general_on_iff by blast
  have "\<forall>v \<in> (ftv_env E - fset As) \<union> ftv A. vimg \<tau> v = tsubst \<mu> (vimg \<theta> v)"
  proof
    fix v
    assume "v \<in> (ftv_env E - fset As) \<union> ftv A"
    then have vV: "v \<in> fset V" using EV AV by blast
    have v0: "v \<in> fset (V |\<union>| h |`| As)" using vV by simp
    have "vimg \<tau> v = vimg ?\<tau>' v" using agree vV by simp
    also have "\<dots> = tsubst \<mu> (vimg \<theta> v)" using eq v0 by blast
    finally show "vimg \<tau> v = tsubst \<mu> (vimg \<theta> v)" .
  qed
  with rS v\<mu> show "\<exists>\<theta> V' \<mu>. r = Some (\<theta>, V') \<and> valid_subst \<mu> \<and>
      (\<forall>v \<in> (ftv_env E - fset As) \<union> ftv A. vimg \<tau> v = tsubst \<mu> (vimg \<theta> v))"
    by blast
qed

text \<open>The case \<open>M N\<close> (not presented in the proof of the paper).  The argument type \<open>C\<close> of rule
  App may contain quantified variables; it is renamed first (note G39 of part 1).\<close>

lemma complete_App:
  assumes IHM: "complete_for M" and IHN: "complete_for N"
  shows "complete_for (App M N)"
  unfolding complete_for_def
proof (intro allI impI)
  fix As E B V \<tau> r
  assume inv: "infer_inv As E B V" and v\<tau>: "valid_subst \<tau>" and As\<tau>: "\<forall>v \<in> fset As. v \<notin> svar \<tau>"
    and ty: "sforall_set As (esubst \<tau> E) \<triangleright> App M N : tsubst \<tau> B" and run: "infer As E (App M N) B V r"
  have vE: "valid_env E" and AsV: "fset As \<subseteq> fset V" and EV: "ftv_env E \<subseteq> fset V"
    and BV: "ftv B \<subseteq> fset V" and AsB: "\<forall>v \<in> fset As. v \<notin> ftv B"
    using inv by (simp_all add: infer_inv_def)
  let ?\<epsilon> = "sforall_set As (esubst \<tau> E)"
  from ty obtain C where tM: "?\<epsilon> \<triangleright> M : C \<rightarrow> tsubst \<tau> B" and tN: "?\<epsilon> \<triangleright> N : C"
    by (auto elim: sdtyping_AppE)
  obtain \<psi> where v\<psi>: "valid_subst \<psi>"
    and \<psi>\<epsilon>: "\<forall>\<epsilon>. fset As \<inter> Ftv_env \<epsilon> = {} \<longrightarrow> ssubst_env \<psi> \<epsilon> = \<epsilon>"
    and \<psi>U: "\<forall>U. (\<forall>u \<in> fset As. u \<notin> ftv U) \<longrightarrow> tsubst \<psi> U = U"
    and \<psi>C: "\<forall>C. \<forall>u \<in> fset As. u \<notin> ftv (tsubst \<psi> C)"
    and "\<forall>u. u \<notin> fset As \<longrightarrow> vimg \<psi> u = var_ty u"
    by (rule As_renaming)
  have F\<epsilon>: "fset As \<inter> Ftv_env ?\<epsilon> = {}" by (auto simp: Ftv_sforall_set)
  have \<tau>B: "\<forall>u \<in> fset As. u \<notin> ftv (tsubst \<tau> B)"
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
  have \<alpha>As: "Inl \<alpha> \<notin> fset As" using \<alpha> AsV by auto
  let ?\<tau>1 = "((fst \<tau>)(\<alpha> := ?C'), snd \<tau>)"
  have v1: "valid_subst ?\<tau>1"
    by (rule valid_subst_fst[where S = "{\<alpha>}", OF v\<tau>]) (use vC' in simp_all)
  have As1: "\<forall>u \<in> fset As. u \<notin> svar ?\<tau>1"
  proof -
    have "svar ?\<tau>1 \<subseteq> svar \<tau> \<union> Inl ` {\<alpha>} \<union> (\<Union>\<beta> \<in> {\<alpha>}. ftv (((fst \<tau>)(\<alpha> := ?C')) \<beta>))"
      by (rule svar_fst_upd) simp
    moreover have "\<forall>u \<in> fset As. u \<notin> ftv ?C'" using \<psi>C by blast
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
    and m1: "\<forall>v \<in> (ftv_env E - fset As) \<union> ftv (TVar \<alpha> \<rightarrow> B). vimg ?\<tau>1 v = tsubst \<mu>\<^sub>1 (vimg \<theta>\<^sub>1 v)"
    by (rule complete_forD[OF IHM I(1) v1 As1 ty1 r1])
  let ?X1 = "(ftv_env E - fset As) \<union> ftv (TVar \<alpha> \<rightarrow> B)"
  have res1: "infer_res As E (TVar \<alpha> \<rightarrow> B) (finsert (Inl \<alpha>) V) \<theta>\<^sub>1 V\<^sub>1"
    using r1[unfolded r1S] I(1) refl by (rule infer_res_Some)
  have v\<theta>1: "valid_subst \<theta>\<^sub>1" and VV1: "fset (finsert (Inl \<alpha>) V) \<subseteq> fset V\<^sub>1" and s1V: "svar \<theta>\<^sub>1 \<subseteq> fset V\<^sub>1"
    using res1 by (simp_all add: infer_res_def res_on_def)
  have As\<theta>1: "\<forall>u \<in> fset As. u \<notin> svar \<theta>\<^sub>1" using res1 I(1) by (rule infer_res_As)
  have X1As: "\<forall>v \<in> ?X1. v \<notin> fset As" using AsB \<alpha>As by auto
  have A\<tau>1: "\<forall>v \<in> ?X1. \<forall>u \<in> fset As. u \<notin> ftv (vimg ?\<tau>1 v)"
    using X1As As1 ftv_vimg_svar[of ?\<tau>1] by blast
  have A\<theta>1: "\<forall>v \<in> ?X1. \<forall>u \<in> fset As. u \<notin> ftv (vimg \<theta>\<^sub>1 v)"
    using X1As As\<theta>1 ftv_vimg_svar[of \<theta>\<^sub>1] by blast
  obtain \<mu>\<^sub>1' where v\<mu>1': "valid_subst \<mu>\<^sub>1'" and m1': "\<forall>v \<in> ?X1. vimg ?\<tau>1 v = tsubst \<mu>\<^sub>1' (vimg \<theta>\<^sub>1 v)"
    and As\<mu>1': "\<forall>u \<in> fset As. u \<notin> svar \<mu>\<^sub>1'"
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
      proof (cases "v \<in> fset As")
        case False
        with vE have "v \<in> ?X1" by blast
        with m1' have "vimg ?\<tau>1 v = tsubst \<mu>\<^sub>1' (vimg \<theta>\<^sub>1 v)" by blast
        then show ?thesis by simp
      next
        case True
        have "v \<notin> sdom \<theta>\<^sub>1" using As\<theta>1 True sdom_subset_svar by blast
        then have t1: "vimg \<theta>\<^sub>1 v = var_ty v" by (simp add: in_sdom_vimg)
        have "v \<notin> sdom \<mu>\<^sub>1'" using As\<mu>1' True sdom_subset_svar by blast
        then have t2: "vimg \<mu>\<^sub>1' v = var_ty v" by (simp add: in_sdom_vimg)
        have "v \<notin> sdom ?\<tau>1" using As1 True sdom_subset_svar by blast
        then have t3: "vimg ?\<tau>1 v = var_ty v" by (simp add: in_sdom_vimg)
        show ?thesis using t1 t2 t3 by simp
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
    and m2: "\<forall>w \<in> (ftv_env (esubst \<theta>\<^sub>1 E) - fset As) \<union> ftv (fst \<theta>\<^sub>1 \<alpha>).
      vimg \<mu>\<^sub>1' w = tsubst \<mu>\<^sub>2 (vimg \<theta>\<^sub>2 w)"
    by (rule complete_forD[OF IHN inv2 v\<mu>1' As\<mu>1' ty2 r2])
  let ?X2 = "(ftv_env (esubst \<theta>\<^sub>1 E) - fset As) \<union> ftv (fst \<theta>\<^sub>1 \<alpha>)"
  have res2: "infer_res As (esubst \<theta>\<^sub>1 E) (fst \<theta>\<^sub>1 \<alpha>) V\<^sub>1 \<theta>\<^sub>2 V\<^sub>2"
    using r2[unfolded r2S] inv2 refl by (rule infer_res_Some)
  have s2X: "svar \<theta>\<^sub>2 \<subseteq> ?X2 \<union> (fset V\<^sub>2 - fset V\<^sub>1)" using res2 by (simp add: infer_res_def res_on_def)
  let ?X = "(ftv_env E - fset As) \<union> ftv B"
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
      (\<forall>v \<in> (ftv_env E - fset As) \<union> ftv B. vimg \<tau> v = tsubst \<mu> (vimg \<theta> v))"
    by blast
qed

lemma ext_esubst_drop: "\<lbrace>x : A\<rbrace> esubst \<theta> (env_drop x E) = \<lbrace>x : A\<rbrace> esubst \<theta> E"
  by (rule env_eqI) (auto simp: elookup_esubst)

text \<open>The case \<open>\<lambda>x.M\<close>, for a context \<open>E\<^sub>0\<close> that binds \<open>x\<close> (not presented in the proof of the
  paper): the given typing, by the first form of rule Lam, gives the substitution of the
  recursive call, and the substitution of that call, extended to the other variables, is a
  unifier for the second step.\<close>

lemma Lam_complete_core:
  assumes IH: "complete_for M"
    and inv: "infer_inv As E\<^sub>0 C W" and x: "elookup E\<^sub>0 x = Some A\<^sub>0"
    and v\<tau>: "valid_subst \<tau>" and As\<tau>: "\<forall>v \<in> fset As. v \<notin> svar \<tau>"
    and ty: "sforall_set As (esubst \<tau> E\<^sub>0) \<triangleright> Lam x M : tsubst \<tau> C"
    and \<alpha>: "Inl \<alpha> |\<notin>| W" and \<beta>: "Inl \<beta> |\<notin>| W" and \<alpha>\<beta>: "\<alpha> \<noteq> \<beta>"
    and r1: "infer As (\<lbrace>x : TVar \<alpha>\<rbrace> env_drop x E\<^sub>0) M (TVar \<beta>) (finsert (Inl \<alpha>) (finsert (Inl \<beta>) W)) r1"
  shows "\<exists>\<theta>\<^sub>1 V\<^sub>1. r1 = Some (\<theta>\<^sub>1, V\<^sub>1) \<and>
    (\<forall>r2. unify (tsubst \<theta>\<^sub>1 C) (tsubst \<theta>\<^sub>1 (TVar \<alpha> \<rightarrow> TVar \<beta>)) V\<^sub>1 r2 \<longrightarrow>
      (\<exists>\<theta>\<^sub>2 V\<^sub>2 \<mu>. r2 = Some (\<theta>\<^sub>2, V\<^sub>2) \<and> valid_subst \<mu> \<and>
         (\<forall>v \<in> (ftv_env E\<^sub>0 - fset As) \<union> ftv C. vimg \<tau> v = tsubst \<mu> (vimg (\<theta>\<^sub>1 \<circ>\<^sub>s \<theta>\<^sub>2) v))))"
proof -
  have vE: "valid_env E\<^sub>0" and vC: "valid_ty C" and AsV: "fset As \<subseteq> fset W"
    and EV: "ftv_env E\<^sub>0 \<subseteq> fset W" and CV: "ftv C \<subseteq> fset W" and AsC: "\<forall>v \<in> fset As. v \<notin> ftv C"
    using inv by (simp_all add: infer_inv_def)
  note I = Lam_inv[OF inv x \<alpha> \<beta> \<alpha>\<beta>]
  have \<alpha>As: "Inl \<alpha> \<notin> fset As" and \<beta>As: "Inl \<beta> \<notin> fset As" using \<alpha> \<beta> AsV by auto
  have xE0: "x |\<in>| edom E\<^sub>0" using x by (cases E\<^sub>0) (auto intro: fmdomI)
  with vE have xp: "x |\<in>| pvar (erow E\<^sub>0)" by (rule edom_pvar)
  let ?\<epsilon> = "sforall_set As (esubst \<tau> E\<^sub>0)"
  have xE': "x |\<in>| edom (esubst \<tau> E\<^sub>0)" using xE0 by (simp add: edom_esubst)
  have x\<epsilon>: "\<forall>m t. ?\<epsilon> = SE m t \<longrightarrow> x |\<in>| fmdom m"
    using sforall_set_SE_edom[of As "esubst \<tau> E\<^sub>0"] xE' by auto
  have "\<exists>c m t A' B'. ?\<epsilon> = SE (fmupd x c m) t \<and> tsubst \<tau> C = A' \<rightarrow> B' \<and>
      SE (fmupd x (smono A') m) t \<triangleright> M : B'"
    using ty x\<epsilon> by (auto elim!: sdtyping_LamE) blast
  then obtain c m t A' B' where \<epsilon>m: "?\<epsilon> = SE (fmupd x c m) t" and CAB: "tsubst \<tau> C = A' \<rightarrow> B'"
    and tyM: "SE (fmupd x (smono A') m) t \<triangleright> M : B'"
    by blast
  have "valid_ty (tsubst \<tau> C)" using sdtyping_valid[OF ty] by simp
  then have vA': "valid_ty A'" and vB': "valid_ty B'" unfolding CAB by simp_all
  have fAB: "ftv A' \<union> ftv B' \<subseteq> ftv C \<union> svar \<tau>"
    using ftv_tsubst_svar[of \<tau> C] by (simp add: CAB)
  have AAs: "\<forall>v \<in> fset As. v \<notin> ftv A'" and BAs: "\<forall>v \<in> fset As. v \<notin> ftv B'"
    using fAB AsC As\<tau> by blast+
  let ?g = "(fst \<tau>)(\<alpha> := A', \<beta> := B')"
  let ?\<tau>1 = "(?g, snd \<tau>)"
  have v1: "valid_subst ?\<tau>1"
    by (rule valid_subst_fst[where S = "{\<alpha>, \<beta>}", OF v\<tau>]) (use vA' vB' \<alpha>\<beta> in auto)
  have As1: "\<forall>v \<in> fset As. v \<notin> svar ?\<tau>1"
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
  have e2: "sforall_set As (esubst ?\<tau>1 (\<lbrace>x : TVar \<alpha>\<rbrace> env_drop x E\<^sub>0)) = SE (fmupd x (smono A') m) t"
  proof -
    have "sforall_set As (\<lbrace>x : A'\<rbrace> esubst \<tau> E\<^sub>0) = SE (fmupd x (sgen (fset As) (smono A')) (fmupd x c m)) t"
      using \<epsilon>m by (rule sforall_set_ext)
    also have "\<dots> = SE (fmupd x (smono A') m) t" by (simp only: sgen_idle[OF AAs] fmupd_idem)
    finally show ?thesis by (simp only: e1)
  qed
  have t\<beta>: "tsubst ?\<tau>1 (TVar \<beta>) = B'" by simp
  have tyM1: "sforall_set As (esubst ?\<tau>1 (\<lbrace>x : TVar \<alpha>\<rbrace> env_drop x E\<^sub>0)) \<triangleright> M : tsubst ?\<tau>1 (TVar \<beta>)"
    using tyM by (simp only: e2 t\<beta>)
  obtain \<theta>\<^sub>1 V\<^sub>1 \<mu>\<^sub>1 where r1S: "r1 = Some (\<theta>\<^sub>1, V\<^sub>1)" and v\<mu>1: "valid_subst \<mu>\<^sub>1"
    and m1: "\<forall>v \<in> (ftv_env (\<lbrace>x : TVar \<alpha>\<rbrace> env_drop x E\<^sub>0) - fset As) \<union> ftv (TVar \<beta>).
      vimg ?\<tau>1 v = tsubst \<mu>\<^sub>1 (vimg \<theta>\<^sub>1 v)"
    by (rule complete_forD[OF IH I(1) v1 As1 tyM1 r1])
  let ?X1 = "(ftv_env (\<lbrace>x : TVar \<alpha>\<rbrace> env_drop x E\<^sub>0) - fset As) \<union> ftv (TVar \<beta>)"
  let ?X0 = "(ftv_env E\<^sub>0 - fset As) \<union> ftv C"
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


text \<open>The case \<open>\<lambda>x.M\<close> when \<open>E\<close> has no \<open>x\<close>-binding and its tail \<open>\<rho>'\<close> is quantified (note H20): the
  typing is by the second form of rule Lam, so \<open>x \<notin> PVar(\<rho>')\<close> and the algorithm does not fail.
  The variables of the images of \<open>\<tau>\<close> are first swapped out of the used set of the recursive call,
  so that the fresh \<open>\<rho>\<close> of the quantified set does not occur in the substitution of the call, and
  the bound tail of the typing is renamed to \<open>\<rho>\<close>.\<close>

lemma LamQ_complete:
  assumes IH: "complete_for M"
    and inv: "infer_inv As E C V" and xn: "elookup E x = None" and q: "Inr (erow E) \<in> fset As"
    and v\<tau>: "valid_subst \<tau>" and As\<tau>: "\<forall>v \<in> fset As. v \<notin> svar \<tau>"
    and ty: "sforall_set As (esubst \<tau> E) \<triangleright> Lam x M : tsubst \<tau> C"
    and run: "infer As E (Lam x M) C V r"
  shows "\<exists>\<theta> V' \<mu>. r = Some (\<theta>, V') \<and> valid_subst \<mu> \<and>
    (\<forall>v \<in> (ftv_env E - fset As) \<union> ftv C. vimg \<tau> v = tsubst \<mu> (vimg \<theta> v))"
proof -
  have vE: "valid_env E" and vC: "valid_ty C" and AsV: "fset As \<subseteq> fset V"
    and EV: "ftv_env E \<subseteq> fset V" and CV: "ftv C \<subseteq> fset V" and AsC: "\<forall>v \<in> fset As. v \<notin> ftv C"
    and to: "tail_only (sforall_set As E)"
    using inv by (simp_all add: infer_inv_def)
  let ?\<rho>' = "erow E"
  have \<rho>'dom: "Inr ?\<rho>' \<notin> sdom \<tau>" using As\<tau> q sdom_subset_svar by blast
  have s\<rho>': "snd \<tau> ?\<rho>' = Env fmempty ?\<rho>'" using \<rho>'dom by (simp add: in_sdom_iff)
  let ?m = "fmmap (sgen (fset As)) (fmmap smono (fmmap (tsubst \<tau>) (ebinds E)))"
  have eE: "esubst \<tau> E = Env (fmmap (tsubst \<tau>) (ebinds E)) ?\<rho>'" using s\<rho>' by (cases E) simp
  have \<epsilon>m: "sforall_set As (esubst \<tau> E) = SE ?m (TBnd ?\<rho>')" using q by (simp add: eE sforall_set_SE)
  have xm: "x |\<notin>| fmdom ?m" using xn by (simp add: elookup_None_iff)
  have ty': "SE ?m (TBnd ?\<rho>') \<triangleright> Lam x M : tsubst \<tau> C" using ty by (simp only: \<epsilon>m)
  have xm': "\<forall>c m0. ?m \<noteq> fmupd x c m0"
  proof (intro allI notI)
    fix c m0
    assume "?m = fmupd x c m0"
    then have "x |\<in>| fmdom ?m" by simp
    with xm show False by simp
  qed
  have "\<exists>A' B' \<rho>''. tsubst \<tau> C = A' \<rightarrow> B' \<and> SE (fmupd x (smono A') ?m) (TBnd \<rho>'') \<triangleright> M : B' \<and>
      x |\<notin>| pvar ?\<rho>' \<and> pvar \<rho>'' = finsert x (pvar ?\<rho>') \<and> Inr \<rho>'' \<notin> Btv_env (SE ?m (TBnd ?\<rho>'))"
    using ty' xm' by (auto elim!: sdtyping_LamE)
  then obtain A' B' \<rho>'' where CAB: "tsubst \<tau> C = A' \<rightarrow> B'"
    and tyM: "SE (fmupd x (smono A') ?m) (TBnd \<rho>'') \<triangleright> M : B'"
    and xp: "x |\<notin>| pvar ?\<rho>'" and p\<rho>'': "pvar \<rho>'' = finsert x (pvar ?\<rho>')"
    by blast
  have qf: "Inr ?\<rho>' |\<in>| As" using q by simp
  from run xn xp qf obtain \<alpha> \<beta> \<rho> r1 where \<alpha>: "Inl \<alpha> |\<notin>| V" and \<beta>: "Inl \<beta> |\<notin>| V" and \<alpha>\<beta>: "\<alpha> \<noteq> \<beta>"
    and \<rho>: "Inr \<rho> |\<notin>| V" and p\<rho>: "pvar \<rho> = finsert x (pvar ?\<rho>')"
    and r1: "infer (finsert (Inr \<rho>) (As |-| {|Inr ?\<rho>'|})) (\<lbrace>x : TVar \<alpha>\<rbrace> Env (ebinds E) \<rho>) M (TVar \<beta>)
      (finsert (Inl \<alpha>) (finsert (Inl \<beta>) (finsert (Inr \<rho>) V))) r1"
    and c1: "case r1 of None \<Rightarrow> r = None | Some (\<theta>\<^sub>1, V\<^sub>1) \<Rightarrow> (\<exists>r2.
       unify (tsubst \<theta>\<^sub>1 C) (tsubst \<theta>\<^sub>1 (TVar \<alpha> \<rightarrow> TVar \<beta>)) V\<^sub>1 r2 \<and>
       r = map_option (\<lambda>(\<theta>\<^sub>2, V\<^sub>2). (\<theta>\<^sub>1 \<circ>\<^sub>s \<theta>\<^sub>2, V\<^sub>2)) r2)"
    by (rule infer_LamE_quant)
  let ?As' = "finsert (Inr \<rho>) (As |-| {|Inr ?\<rho>'|})"
  let ?E' = "\<lbrace>x : TVar \<alpha>\<rbrace> Env (ebinds E) \<rho>"
  let ?W = "finsert (Inl \<alpha>) (finsert (Inl \<beta>) (finsert (Inr \<rho>) V))"
  note I = LamQ_inv[OF inv xn q \<alpha> \<beta> \<alpha>\<beta> \<rho> p\<rho>]
  have \<alpha>As: "Inl \<alpha> \<notin> fset As" and \<beta>As: "Inl \<beta> \<notin> fset As" and \<rho>As: "Inr \<rho> \<notin> fset As"
    using \<alpha> \<beta> \<rho> AsV by auto
  have \<rho>E: "Inr \<rho> \<notin> ftv_env E" using \<rho> EV by auto
  define Q where "Q = (\<Union>v \<in> fset V - fset As. ftv (vimg \<tau> v)) \<union> ftv A' \<union> ftv B'"
  have finQ: "finite Q" by (simp add: Q_def)
  have fAB: "ftv A' \<union> ftv B' \<subseteq> ftv C \<union> svar \<tau>" using ftv_tsubst_svar[of \<tau> C] by (simp add: CAB)
  have QAs: "Q \<inter> fset As = {}"
  proof -
    have "ftv (vimg \<tau> v) \<inter> fset As = {}" if "v \<notin> fset As" for v
      using ftv_vimg_svar[of \<tau> v] As\<tau> that by blast
    then show ?thesis using fAB AsC As\<tau> by (auto simp: Q_def)
  qed
  define S where "S = Abs_fset (Q \<inter> fset ?W)"
  have fS: "fset S = Q \<inter> fset ?W" using finQ by (simp add: S_def Abs_fset_inverse)
  define Z where "Z = Q \<union> fset ?W \<union> fset As"
  have finZ: "finite Z" using finQ by (simp add: Z_def)
  obtain \<pi> where v\<pi>: "valid_subst \<pi>" and \<pi>\<pi>: "\<pi> \<circ>\<^sub>s \<pi> = id_subst"
    and out: "\<forall>w \<in> fset S. \<exists>w'. vimg \<pi> w = var_ty w' \<and> w' \<notin> Z \<union> fset S"
    and keep: "\<forall>w \<in> Z. w \<notin> fset S \<longrightarrow> vimg \<pi> w = var_ty w"
    and s\<pi>: "svar \<pi> \<subseteq> fset S \<union> - (Z \<union> fset S)"
    by (rule swap_subst[OF finZ])
  have As\<pi>: "\<forall>v \<in> fset As. v \<notin> svar \<pi>" using s\<pi> fS QAs by (auto simp: Z_def)
  have QZ: "Q \<subseteq> Z" and WZ: "fset ?W \<subseteq> Z" by (auto simp: Z_def)
  have QW: "Q \<inter> fset ?W \<subseteq> fset S" by (simp add: fS)
  note SO = swap_ftv_out[OF out keep QZ WZ QW]
  let ?\<tau>' = "srestrict (\<tau> \<circ>\<^sub>s \<pi>) (fset V - fset As)"
  have v\<tau>': "valid_subst ?\<tau>'" using valid_scomp[OF v\<tau> v\<pi>] by (rule valid_srestrict)
  have \<tau>'V: "vimg ?\<tau>' v = tsubst \<pi> (vimg \<tau> v)" if "v \<in> fset V" for v
  proof (cases "v \<in> fset As")
    case True
    then have "v \<notin> sdom \<tau>" using As\<tau> sdom_subset_svar by blast
    then have "vimg \<tau> v = var_ty v" by (simp add: in_sdom_vimg)
    moreover have "vimg \<pi> v = var_ty v"
      using keep True QAs by (auto simp: Z_def fS)
    ultimately show ?thesis using True by (simp add: vimg_srestrict)
  next
    case False
    then show ?thesis using that by (simp add: vimg_srestrict)
  qed
  have QV: "ftv (vimg \<tau> v) \<subseteq> Q" if "v \<in> fset V" "v \<notin> fset As" for v using that by (auto simp: Q_def)
  have \<tau>'W: "ftv (vimg ?\<tau>' v) \<inter> fset ?W = {}" if "v \<in> fset V" "v \<notin> fset As" for v
    using SO(1)[OF QV[OF that]] \<tau>'V[OF that(1)] by simp
  have \<tau>'As: "ftv (vimg ?\<tau>' v) \<inter> fset As = {}" if "v \<notin> fset As" for v
  proof (cases "v \<in> fset V")
    case True
    have e: "vimg ?\<tau>' v = tsubst \<pi> (vimg \<tau> v)" by (rule \<tau>'V[OF True])
    have "ftv (tsubst \<pi> (vimg \<tau> v)) \<subseteq> ftv (vimg \<tau> v) \<union> svar \<pi>" by (rule ftv_tsubst_svar)
    moreover have "ftv (vimg \<tau> v) \<inter> fset As = {}" using ftv_vimg_svar[of \<tau> v] As\<tau> that by blast
    ultimately show ?thesis unfolding e using As\<pi> by blast
  next
    case False
    then show ?thesis using that by (simp add: vimg_srestrict)
  qed
  have sd\<tau>': "sdom ?\<tau>' \<subseteq> fset V - fset As" by (simp add: sdom_srestrict)
  have As\<tau>': "\<forall>v \<in> fset As. v \<notin> svar ?\<tau>'"
  proof (intro ballI notI)
    fix u
    assume u: "u \<in> fset As" and us: "u \<in> svar ?\<tau>'"
    then obtain v where v: "v \<in> sdom ?\<tau>'" and uv: "u = v \<or> u \<in> ftv (vimg ?\<tau>' v)" by (auto simp: svar_def)
    have "v \<notin> fset As" using v sd\<tau>' by blast
    with uv u \<tau>'As show False by blast
  qed
  have \<rho>\<tau>': "Inr \<rho> \<notin> svar ?\<tau>'"
  proof
    assume "Inr \<rho> \<in> svar ?\<tau>'"
    then obtain v where v: "v \<in> sdom ?\<tau>'" and uv: "Inr \<rho> = v \<or> Inr \<rho> \<in> ftv (vimg ?\<tau>' v)"
      by (auto simp: svar_def)
    have vV: "v \<in> fset V" "v \<notin> fset As" using v sd\<tau>' by auto
    show False
    proof (cases "Inr \<rho> = v")
      case True
      with vV \<rho> show False by auto
    next
      case False
      with uv have "Inr \<rho> \<in> ftv (vimg ?\<tau>' v)" by blast
      with \<tau>'W[OF vV] show False by auto
    qed
  qed
  let ?A'' = "tsubst \<pi> A'"
  let ?B'' = "tsubst \<pi> B'"
  have QA: "ftv A' \<subseteq> Q" and QB: "ftv B' \<subseteq> Q" by (auto simp: Q_def)
  have A''W: "ftv ?A'' \<inter> fset ?W = {}" and B''W: "ftv ?B'' \<inter> fset ?W = {}"
    using SO(1)[OF QA] SO(1)[OF QB] by simp_all
  have A''As: "\<forall>u \<in> fset As. u \<notin> ftv ?A''" and B''As: "\<forall>u \<in> fset As. u \<notin> ftv ?B''"
  proof -
    have "ftv ?A'' \<subseteq> ftv A' \<union> svar \<pi>" and "ftv ?B'' \<subseteq> ftv B' \<union> svar \<pi>" by (rule ftv_tsubst_svar)+
    then show "\<forall>u \<in> fset As. u \<notin> ftv ?A''" and "\<forall>u \<in> fset As. u \<notin> ftv ?B''"
      using fAB AsC As\<tau> As\<pi> by blast+
  qed
  have vAB: "valid_ty (tsubst \<tau> C)" using sdtyping_valid[OF ty] by simp
  have vA'': "valid_ty ?A''" and vB'': "valid_ty ?B''"
    using vAB v\<pi> by (simp_all add: CAB valid_tsubst)
  let ?g = "(fst ?\<tau>')(\<alpha> := ?A'', \<beta> := ?B'')"
  let ?\<tau>1 = "(?g, snd ?\<tau>')"
  have v1: "valid_subst ?\<tau>1"
    by (rule valid_subst_fst[where S = "{\<alpha>, \<beta>}", OF v\<tau>']) (use vA'' vB'' \<alpha>\<beta> in auto)
  have s1: "svar ?\<tau>1 \<subseteq> svar ?\<tau>' \<union> {Inl \<alpha>, Inl \<beta>} \<union> ftv ?A'' \<union> ftv ?B''"
  proof -
    have "svar ?\<tau>1 \<subseteq> svar ?\<tau>' \<union> Inl ` {\<alpha>, \<beta>} \<union> (\<Union>b \<in> {\<alpha>, \<beta>}. ftv (?g b))" by (rule svar_fst_upd) auto
    moreover have "(\<Union>b \<in> {\<alpha>, \<beta>}. ftv (?g b)) = ftv ?A'' \<union> ftv ?B''" using \<alpha>\<beta> by auto
    ultimately show ?thesis by auto
  qed
  have As'1: "\<forall>v \<in> fset ?As'. v \<notin> svar ?\<tau>1"
  proof
    fix v
    assume v: "v \<in> fset ?As'"
    then consider "v = Inr \<rho>" | "v \<in> fset As" by auto
    then show "v \<notin> svar ?\<tau>1"
    proof cases
      case 1
      have "Inr \<rho> \<in> fset ?W" by simp
      then show ?thesis using 1 s1 \<rho>\<tau>' A''W B''W by auto
    next
      case 2
      then show ?thesis using s1 As\<tau>' A''As B''As \<alpha>As \<beta>As by auto
    qed
  qed
  have ag1: "vimg ?\<tau>1 v = vimg ?\<tau>' v" if "v \<in> fset V" for v
  proof -
    have "v \<noteq> Inl \<alpha>" "v \<noteq> Inl \<beta>" using that \<alpha> \<beta> by auto
    then show ?thesis by (cases v) auto
  qed
  have \<rho>1: "Inr \<rho> \<notin> sdom ?\<tau>1" using As'1 sdom_subset_svar by auto
  have s\<rho>1: "snd ?\<tau>1 \<rho> = Env fmempty \<rho>" using \<rho>1 by (simp add: in_sdom_iff)
  have m\<tau>: "fmmap (tsubst ?\<tau>1) (ebinds E) = fmmap (tsubst ?\<tau>') (ebinds E)"
  proof (rule fmap.map_cong0)
    fix A
    assume "A \<in> fmran' (ebinds E)"
    then obtain y where A: "elookup E y = Some A" by (auto simp: fmlookup_ran'_iff)
    have "ftv A \<subseteq> fset V" using ftv_elookup_subset[OF A] EV by blast
    then show "tsubst ?\<tau>1 A = tsubst ?\<tau>' A" using ag1 by (intro sagree_tsubst) blast
  qed
  have x\<rho>: "x |\<in>| pvar \<rho>" using p\<rho> by simp
  have eE1: "esubst ?\<tau>1 ?E' = \<lbrace>x : ?A''\<rbrace> Env (fmmap (tsubst ?\<tau>') (ebinds E)) \<rho>"
  proof -
    have a: "esubst ?\<tau>1 ?E' = \<lbrace>x : tsubst ?\<tau>1 (TVar \<alpha>)\<rbrace> esubst ?\<tau>1 (Env (ebinds E) \<rho>)"
      using v1 x\<rho> by (intro esubst_ext) simp_all
    have b: "tsubst ?\<tau>1 (TVar \<alpha>) = ?A''" using \<alpha>\<beta> by simp
    have c: "esubst ?\<tau>1 (Env (ebinds E) \<rho>) = Env (fmmap (tsubst ?\<tau>') (ebinds E)) \<rho>"
      using s\<rho>1 m\<tau> by simp
    show ?thesis by (simp only: a b c)
  qed
  have tyIH: "sforall_set ?As' (esubst ?\<tau>1 ?E') \<triangleright> M : tsubst ?\<tau>1 (TVar \<beta>)"
  proof -
    let ?m' = "fmmap (sgen (fset As)) (fmmap smono (fmmap (tsubst ?\<tau>') (ebinds E)))"
    have mm: "fmmap (sgen (fset ?As')) (fmmap smono (fmmap (tsubst ?\<tau>') (ebinds E))) = ?m'"
      by (rule LamQ_ctx[OF q to \<rho>E \<rho>As As\<tau>' \<rho>\<tau>'])
    have ctx0: "sforall_set ?As' (Env (fmmap (tsubst ?\<tau>') (ebinds E)) \<rho>) = SE ?m' (TBnd \<rho>)"
      using mm by (simp add: sforall_set_SE)
    have \<alpha>i: "\<forall>v \<in> fset ?As'. v \<notin> ftv ?A''" using A''As A''W by auto
    have ctx: "sforall_set ?As' (esubst ?\<tau>1 ?E') = SE (fmupd x (smono ?A'') ?m') (TBnd \<rho>)"
      by (simp only: eE1 sforall_set_ext[OF ctx0] sgen_idle[OF \<alpha>i])
    have m\<pi>: "fmmap (ssubst \<pi>) ?m = ?m'"
    proof -
      have "fmmap (ssubst \<pi>) ?m = fmmap (\<lambda>A. ssubst \<pi> (sgen (fset As) (smono (tsubst \<tau> A)))) (ebinds E)"
        by (simp add: fmap.map_comp o_def)
      also have "\<dots> = fmmap (\<lambda>A. sgen (fset As) (smono (tsubst ?\<tau>' A))) (ebinds E)"
      proof (rule fmap.map_cong0)
        fix A
        assume "A \<in> fmran' (ebinds E)"
        then obtain y where A: "elookup E y = Some A" by (auto simp: fmlookup_ran'_iff)
        have AV: "ftv A \<subseteq> fset V" using ftv_elookup_subset[OF A] EV by blast
        have "tsubst ?\<tau>' A = tsubst (\<tau> \<circ>\<^sub>s \<pi>) A"
          by (rule sagree_tsubst) (use AV \<tau>'V in auto)
        then have eq: "tsubst ?\<tau>' A = tsubst \<pi> (tsubst \<tau> A)" by (simp add: tsubst_scomp)
        have "ssubst \<pi> (sgen (fset As) (smono (tsubst \<tau> A))) = sgen (fset As) (ssubst \<pi> (smono (tsubst \<tau> A)))"
          by (rule ssubst_sclose_map(1)) (use As\<pi> in \<open>auto simp: gen_tmap_def gen_emap_def split: if_splits\<close>)
        then show "ssubst \<pi> (sgen (fset As) (smono (tsubst \<tau> A))) = sgen (fset As) (smono (tsubst ?\<tau>' A))"
          by (simp add: eq)
      qed
      also have "\<dots> = ?m'" by (simp add: fmap.map_comp o_def)
      finally show ?thesis .
    qed
    have ty\<pi>: "SE (fmupd x (smono ?A'') ?m') (TBnd \<rho>'') \<triangleright> M : ?B''"
    proof -
      have "ssubst_env \<pi> (SE (fmupd x (smono A') ?m) (TBnd \<rho>'')) \<triangleright> M : tsubst \<pi> B'"
        by (rule Lemma_8[OF tyM v\<pi>])
      moreover have "ssubst_env \<pi> (SE (fmupd x (smono A') ?m) (TBnd \<rho>'')) =
          SE (fmupd x (smono ?A'') ?m') (TBnd \<rho>'')"
        using m\<pi> by (simp add: fmmap_fmupd)
      ultimately show ?thesis by simp
    qed
    have Bm': "\<forall>s \<in> fmran' (fmupd x (smono ?A'') ?m'). Inr \<rho> \<notin> Btv s"
    proof
      fix s
      assume "s \<in> fmran' (fmupd x (smono ?A'') ?m')"
      then obtain y where "fmlookup (fmupd x (smono ?A'') ?m') y = Some s" by (auto simp: fmlookup_ran'_iff)
      then show "Inr \<rho> \<notin> Btv s" using \<rho>As by (auto simp: Btv_sgen_smono split: if_splits)
    qed
    have le: "SE (fmupd x (smono ?A'') ?m') (TBnd \<rho>) \<preceq>\<^sub>e SE (fmupd x (smono ?A'') ?m') (TBnd \<rho>'')"
      unfolding gen_inst_env_iff by (rule sinsts_env_tail_rename) (use p\<rho> p\<rho>'' Bm' in simp_all)
    have vn: "valid_senv (SE (fmupd x (smono ?A'') ?m') (TBnd \<rho>))"
    proof -
      have "valid_senv (SE (fmupd x (smono ?A'') ?m') (TBnd \<rho>''))" using sdtyping_valid[OF ty\<pi>] by simp
      then show ?thesis using p\<rho> p\<rho>'' by simp
    qed
    have tn: "tail_only (SE (fmupd x (smono ?A'') ?m') (TBnd \<rho>))"
    proof -
      have "Inr \<rho> \<notin> Btv s" if "fmlookup (fmupd x (smono ?A'') ?m') y = Some s" for y s
        using Bm' fmran'I[OF that] by blast
      then show ?thesis by (simp only: tail_only_TBnd) blast
    qed
    have t\<beta>: "tsubst ?\<tau>1 (TVar \<beta>) = ?B''" using \<alpha>\<beta> by simp
    have "SE (fmupd x (smono ?A'') ?m') (TBnd \<rho>) \<triangleright> M : ?B''" using ty\<pi> le vn tn by (rule Lemma_3)
    then show ?thesis by (simp only: ctx t\<beta>)
  qed
  obtain \<theta>\<^sub>1 V\<^sub>1 \<mu>\<^sub>1 where r1S: "r1 = Some (\<theta>\<^sub>1, V\<^sub>1)" and v\<mu>1: "valid_subst \<mu>\<^sub>1"
    and m1: "\<forall>v \<in> (ftv_env ?E' - fset ?As') \<union> ftv (TVar \<beta>). vimg ?\<tau>1 v = tsubst \<mu>\<^sub>1 (vimg \<theta>\<^sub>1 v)"
    by (rule complete_forD[OF IH I(1) v1 As'1 tyIH r1])
  let ?X1 = "(ftv_env ?E' - fset ?As') \<union> ftv (TVar \<beta>)"
  let ?X0 = "(ftv_env E - fset As) \<union> ftv C"
  have res1: "infer_res ?As' ?E' (TVar \<beta>) ?W \<theta>\<^sub>1 V\<^sub>1" using r1[unfolded r1S] I(1) refl by (rule infer_res_Some)
  have v\<theta>1: "valid_subst \<theta>\<^sub>1" and WV1: "fset ?W \<subseteq> fset V\<^sub>1" and s1V: "svar \<theta>\<^sub>1 \<subseteq> fset V\<^sub>1"
    and s1X: "svar \<theta>\<^sub>1 \<subseteq> ?X1 \<union> (fset V\<^sub>1 - fset ?W)"
    using res1 unfolding infer_res_def res_on_def by blast+
  have X0: "?X0 \<subseteq> fset V" using EV CV by blast
  have Z0: "\<forall>v \<in> ?X0 - ?X1. v \<notin> svar \<theta>\<^sub>1"
  proof
    fix v
    assume v: "v \<in> ?X0 - ?X1"
    then have "v \<in> fset ?W" using X0 by auto
    with v s1X show "v \<notin> svar \<theta>\<^sub>1" by blast
  qed
  obtain \<mu>\<^sub>1' where v\<mu>1': "valid_subst \<mu>\<^sub>1'"
    and m1': "\<forall>v \<in> ?X1 \<union> (?X0 - ?X1). vimg ?\<tau>1 v = tsubst \<mu>\<^sub>1' (vimg \<theta>\<^sub>1 v)"
    by (rule mg_extend[OF m1 Z0 v\<mu>1 v1])
  have m0: "\<forall>v \<in> ?X0. vimg ?\<tau>1 v = tsubst \<mu>\<^sub>1' (vimg \<theta>\<^sub>1 v)" using m1' by blast
  have xd: "x |\<notin>| edom (Env (ebinds E) \<rho>)" using xn by (simp add: elookup_None_iff)
  have \<alpha>X1: "Inl \<alpha> \<in> ?X1" using ftv_env_ext[OF xd, of "TVar \<alpha>"] \<alpha>As by auto
  have \<beta>X1: "Inl \<beta> \<in> ?X1" by simp
  have t1: "tsubst \<mu>\<^sub>1' (tsubst \<theta>\<^sub>1 C) = ?A'' \<rightarrow> ?B''"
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
    also have "\<dots> = tsubst ?\<tau>' C" by (rule sagree_tsubst) (use CV ag1 in blast)
    also have "\<dots> = tsubst \<pi> (tsubst \<tau> C)"
    proof -
      have "tsubst ?\<tau>' C = tsubst (\<tau> \<circ>\<^sub>s \<pi>) C" by (rule sagree_tsubst) (use CV \<tau>'V in auto)
      then show ?thesis by (simp add: tsubst_scomp)
    qed
    also have "\<dots> = ?A'' \<rightarrow> ?B''" by (simp add: CAB)
    finally show ?thesis .
  qed
  have t2: "tsubst \<mu>\<^sub>1' (tsubst \<theta>\<^sub>1 (TVar \<alpha> \<rightarrow> TVar \<beta>)) = ?A'' \<rightarrow> ?B''"
  proof -
    have "vimg ?\<tau>1 (Inl \<alpha>) = tsubst \<mu>\<^sub>1' (vimg \<theta>\<^sub>1 (Inl \<alpha>))" using m1' \<alpha>X1 by blast
    moreover have "vimg ?\<tau>1 (Inl \<beta>) = tsubst \<mu>\<^sub>1' (vimg \<theta>\<^sub>1 (Inl \<beta>))" using m1' \<beta>X1 by blast
    ultimately show ?thesis using \<alpha>\<beta> by simp
  qed
  have unif: "ty_unifier \<mu>\<^sub>1' (tsubst \<theta>\<^sub>1 C) (tsubst \<theta>\<^sub>1 (TVar \<alpha> \<rightarrow> TVar \<beta>))"
    unfolding ty_unifier_def using v\<mu>1' t1 t2 by simp
  have U: "valid_ty (tsubst \<theta>\<^sub>1 C)" "valid_ty (tsubst \<theta>\<^sub>1 (TVar \<alpha> \<rightarrow> TVar \<beta>))"
    "ftv (tsubst \<theta>\<^sub>1 C) \<union> ftv (tsubst \<theta>\<^sub>1 (TVar \<alpha> \<rightarrow> TVar \<beta>)) \<subseteq> fset V\<^sub>1"
    using I(3)[OF res1] by blast+
  have c1': "\<exists>r2. unify (tsubst \<theta>\<^sub>1 C) (tsubst \<theta>\<^sub>1 (TVar \<alpha> \<rightarrow> TVar \<beta>)) V\<^sub>1 r2 \<and>
      r = map_option (\<lambda>(\<theta>\<^sub>2, V\<^sub>2). (\<theta>\<^sub>1 \<circ>\<^sub>s \<theta>\<^sub>2, V\<^sub>2)) r2"
    using c1[unfolded r1S] by (simp only: option.case prod.case)
  then obtain r2 where u: "unify (tsubst \<theta>\<^sub>1 C) (tsubst \<theta>\<^sub>1 (TVar \<alpha> \<rightarrow> TVar \<beta>)) V\<^sub>1 r2"
    and rr: "r = map_option (\<lambda>(\<theta>\<^sub>2, V\<^sub>2). (\<theta>\<^sub>1 \<circ>\<^sub>s \<theta>\<^sub>2, V\<^sub>2)) r2"
    by blast
  obtain \<theta>\<^sub>2 V\<^sub>2 where r2S: "r2 = Some (\<theta>\<^sub>2, V\<^sub>2)" and mg: "more_general_on \<theta>\<^sub>2 \<mu>\<^sub>1' (fset V\<^sub>1)"
    using Theorem_5_on_used[OF U unif u] by blast
  then obtain \<mu> where v\<mu>: "valid_subst \<mu>" and m2: "\<forall>w \<in> fset V\<^sub>1. vimg \<mu>\<^sub>1' w = tsubst \<mu> (vimg \<theta>\<^sub>2 w)"
    unfolding more_general_on_iff by blast
  have sub: "\<forall>v \<in> ?X0. ftv (vimg \<theta>\<^sub>1 v) \<subseteq> fset V\<^sub>1"
  proof
    fix v
    assume "v \<in> ?X0"
    then have "v \<in> fset V\<^sub>1" using X0 WV1 by auto
    moreover have "ftv (vimg \<theta>\<^sub>1 v) \<subseteq> insert v (svar \<theta>\<^sub>1)" by (rule ftv_vimg_svar)
    ultimately show "ftv (vimg \<theta>\<^sub>1 v) \<subseteq> fset V\<^sub>1" using s1V by blast
  qed
  have m: "\<forall>v \<in> ?X0. vimg ?\<tau>1 v = tsubst \<mu> (vimg (\<theta>\<^sub>1 \<circ>\<^sub>s \<theta>\<^sub>2) v)"
    by (rule mg_compose_on[OF m0 m2 sub])
  have fin: "\<forall>v \<in> ?X0. vimg \<tau> v = tsubst (\<mu> \<circ>\<^sub>s \<pi>) (vimg (\<theta>\<^sub>1 \<circ>\<^sub>s \<theta>\<^sub>2) v)"
  proof
    fix v
    assume v: "v \<in> ?X0"
    then have vV: "v \<in> fset V" using X0 by blast
    have "vimg \<tau> v = tsubst \<pi> (tsubst \<pi> (vimg \<tau> v))" using swap_involutive(1)[OF \<pi>\<pi>] by simp
    also have "\<dots> = tsubst \<pi> (vimg ?\<tau>' v)" using \<tau>'V[OF vV] by simp
    also have "\<dots> = tsubst \<pi> (vimg ?\<tau>1 v)" using ag1[OF vV] by simp
    also have "\<dots> = tsubst \<pi> (tsubst \<mu> (vimg (\<theta>\<^sub>1 \<circ>\<^sub>s \<theta>\<^sub>2) v))" using m v by simp
    also have "\<dots> = tsubst (\<mu> \<circ>\<^sub>s \<pi>) (vimg (\<theta>\<^sub>1 \<circ>\<^sub>s \<theta>\<^sub>2) v)" by (simp add: tsubst_scomp)
    finally show "vimg \<tau> v = tsubst (\<mu> \<circ>\<^sub>s \<pi>) (vimg (\<theta>\<^sub>1 \<circ>\<^sub>s \<theta>\<^sub>2) v)" .
  qed
  have "r = Some (\<theta>\<^sub>1 \<circ>\<^sub>s \<theta>\<^sub>2, V\<^sub>2)" using rr r2S by simp
  moreover have "valid_subst (\<mu> \<circ>\<^sub>s \<pi>)" using v\<mu> v\<pi> by (rule valid_scomp)
  ultimately show ?thesis using fin by blast
qed

text \<open>The case \<open>\<lambda>x.M\<close> (not presented in the proof of the paper).  When \<open>E\<close> has no \<open>x\<close>-binding and
  its tail \<open>\<rho>'\<close> is not quantified, the typing is by the first form of rule Lam and puts the
  binding of \<open>x\<close> in \<open>\<rho>'\<tau>\<close>; so \<open>x \<notin> PVar(\<rho>')\<close>, and the substitution \<open>[\<rho>' := {x : \<gamma>}\<rho>]\<close> of
  Definition 25 is followed by \<open>\<tau>\<close> extended by \<open>\<gamma>\<close> and \<open>\<rho>\<close>, as in part 1.\<close>

lemma complete_Lam:
  assumes IH: "complete_for M"
  shows "complete_for (Lam x M)"
  unfolding complete_for_def
proof (intro allI impI)
  fix As E C V \<tau> r
  assume inv: "infer_inv As E C V" and v\<tau>: "valid_subst \<tau>" and As\<tau>: "\<forall>v \<in> fset As. v \<notin> svar \<tau>"
    and ty: "sforall_set As (esubst \<tau> E) \<triangleright> Lam x M : tsubst \<tau> C" and run: "infer As E (Lam x M) C V r"
  have vE: "valid_env E" and vC: "valid_ty C" and AsV: "fset As \<subseteq> fset V"
    and EV: "ftv_env E \<subseteq> fset V" and CV: "ftv C \<subseteq> fset V" and AsC: "\<forall>v \<in> fset As. v \<notin> ftv C"
    using inv by (simp_all add: infer_inv_def)
  show "\<exists>\<theta> V' \<mu>. r = Some (\<theta>, V') \<and> valid_subst \<mu> \<and>
      (\<forall>v \<in> (ftv_env E - fset As) \<union> ftv C. vimg \<tau> v = tsubst \<mu> (vimg \<theta> v))"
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
          (\<forall>v \<in> (ftv_env E - fset As) \<union> ftv C. vimg \<tau> v = tsubst \<mu> (vimg (\<theta>\<^sub>1 \<circ>\<^sub>s \<theta>\<^sub>2) v)))"
      using Lam_complete_core[OF IH inv Some v\<tau> As\<tau> ty \<alpha> \<beta> \<alpha>\<beta> r1] by blast
    from cont r1S obtain r2 where u: "unify (tsubst \<theta>\<^sub>1 C) (tsubst \<theta>\<^sub>1 (TVar \<alpha> \<rightarrow> TVar \<beta>)) V\<^sub>1 r2"
      and rr: "r = map_option (\<lambda>(\<theta>\<^sub>2, V\<^sub>2). (\<theta>\<^sub>1 \<circ>\<^sub>s \<theta>\<^sub>2, V\<^sub>2)) r2"
      by blast
    from all2 u obtain \<theta>\<^sub>2 V\<^sub>2 \<mu> where r2S: "r2 = Some (\<theta>\<^sub>2, V\<^sub>2)" and v\<mu>: "valid_subst \<mu>"
      and m: "\<forall>v \<in> (ftv_env E - fset As) \<union> ftv C. vimg \<tau> v = tsubst \<mu> (vimg (\<theta>\<^sub>1 \<circ>\<^sub>s \<theta>\<^sub>2) v)"
      by blast
    have "r = Some (\<theta>\<^sub>1 \<circ>\<^sub>s \<theta>\<^sub>2, V\<^sub>2)" using rr r2S by simp
    with v\<mu> m show ?thesis by blast
  next
    case None
    note xn = None
    show ?thesis
    proof (cases "Inr (erow E) \<in> fset As")
      case True
      then show ?thesis by (rule LamQ_complete[OF IH inv xn _ v\<tau> As\<tau> ty run])
    next
      case nq: False
      let ?\<epsilon> = "sforall_set As (esubst \<tau> E)"
      have notq: "Inr (erow (esubst \<tau> E)) \<notin> fset As"
      proof (cases "Inr (erow E) \<in> sdom \<tau>")
        case True
        have "Inr (erow (snd \<tau> (erow E))) \<in> ftv (vimg \<tau> (Inr (erow E)))" by (cases "snd \<tau> (erow E)") simp
        moreover have "ftv (vimg \<tau> (Inr (erow E))) \<subseteq> svar \<tau>" using True by (rule ftv_vimg_subset_svar)
        moreover have "erow (esubst \<tau> E) = erow (snd \<tau> (erow E))" by (cases E) simp
        ultimately show ?thesis using As\<tau> by auto
      next
        case False
        then have "snd \<tau> (erow E) = Env fmempty (erow E)" by (simp add: in_sdom_iff)
        then have "erow (esubst \<tau> E) = erow E" by (cases E) simp
        with nq show ?thesis by simp
      qed
      have tlF: "\<forall>m t. ?\<epsilon> = SE m t \<longrightarrow> t = TFree (erow (esubst \<tau> E))"
        using notq by (auto simp: sforall_set_SE)
      have "\<exists>c m t. ?\<epsilon> = SE (fmupd x c m) t" using ty tlF by (auto elim!: sdtyping_LamE)
      then obtain c m t where \<epsilon>m: "?\<epsilon> = SE (fmupd x c m) t" by blast
      have xE': "x |\<in>| edom (esubst \<tau> E)" using sforall_set_SE_edom[OF \<epsilon>m, symmetric] by simp
      let ?F = "snd \<tau> (erow E)"
      have xF: "x |\<in>| edom ?F" using xn xE' by (auto simp: edom_esubst elookup_None_iff)
      have xp: "x |\<notin>| pvar (erow E)"
        using xF valid_substD(3)[OF v\<tau>, of "erow E"] by (auto simp: fset_eq_iff)
      have nq': "Inr (erow E) |\<notin>| As" using nq by simp
      from run xn xp nq' obtain \<alpha> \<beta> \<gamma> \<rho> r1 where \<alpha>: "Inl \<alpha> |\<notin>| V" and \<beta>: "Inl \<beta> |\<notin>| V"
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
      note S = LamU_subst[OF inv xp nq \<gamma> \<rho> p\<rho>]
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
      have \<gamma>As: "Inl \<gamma> \<notin> fset As" and \<rho>As: "Inr \<rho> \<notin> fset As" using \<gamma> \<rho> AsV by auto
      have As0: "\<forall>v \<in> fset As. v \<notin> svar ?\<tau>0"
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
          using s1 s2 fT fF fF' by blast
        then show ?thesis using As\<tau> \<gamma>As \<rho>As nq by blast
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
            (\<forall>v \<in> (ftv_env (esubst ?\<sigma> E) - fset As) \<union> ftv (tsubst ?\<sigma> C).
               vimg ?\<tau>0 v = tsubst \<mu> (vimg (\<theta>\<^sub>1 \<circ>\<^sub>s \<theta>\<^sub>2) v)))"
        using Lam_complete_core[OF IH S(3) S(2) v0 As0 ty0 \<alpha>W \<beta>W \<alpha>\<beta> r1] by blast
      have c1': "\<exists>r2. unify (tsubst \<theta>\<^sub>1 (tsubst ?\<sigma> C)) (tsubst \<theta>\<^sub>1 (TVar \<alpha> \<rightarrow> TVar \<beta>)) V\<^sub>1 r2 \<and>
          r = map_option (\<lambda>(\<theta>\<^sub>2, V\<^sub>2). (?\<sigma> \<circ>\<^sub>s \<theta>\<^sub>1 \<circ>\<^sub>s \<theta>\<^sub>2, V\<^sub>2)) r2"
        using c1[unfolded r1S] by (simp only: option.case prod.case)
      then obtain r2 where u: "unify (tsubst \<theta>\<^sub>1 (tsubst ?\<sigma> C)) (tsubst \<theta>\<^sub>1 (TVar \<alpha> \<rightarrow> TVar \<beta>)) V\<^sub>1 r2"
        and rr: "r = map_option (\<lambda>(\<theta>\<^sub>2, V\<^sub>2). (?\<sigma> \<circ>\<^sub>s \<theta>\<^sub>1 \<circ>\<^sub>s \<theta>\<^sub>2, V\<^sub>2)) r2"
        by blast
      from all2 u obtain \<theta>\<^sub>2 V\<^sub>2 \<mu> where r2S: "r2 = Some (\<theta>\<^sub>2, V\<^sub>2)" and v\<mu>: "valid_subst \<mu>"
        and m0: "\<forall>v \<in> (ftv_env (esubst ?\<sigma> E) - fset As) \<union> ftv (tsubst ?\<sigma> C).
          vimg ?\<tau>0 v = tsubst \<mu> (vimg (\<theta>\<^sub>1 \<circ>\<^sub>s \<theta>\<^sub>2) v)"
        by blast
      have sub: "\<forall>v \<in> (ftv_env E - fset As) \<union> ftv C.
          ftv (vimg ?\<sigma> v) \<subseteq> (ftv_env (esubst ?\<sigma> E) - fset As) \<union> ftv (tsubst ?\<sigma> C)"
      proof
        fix v
        assume v: "v \<in> (ftv_env E - fset As) \<union> ftv C"
        have As': "\<forall>u \<in> fset As. u \<notin> ftv (vimg ?\<sigma> v)"
        proof -
          have "ftv (vimg ?\<sigma> v) \<subseteq> insert v (svar ?\<sigma>)" by (rule ftv_vimg_svar)
          moreover have "v \<notin> fset As" using v AsC by auto
          ultimately show ?thesis using S(4) by blast
        qed
        from v show "ftv (vimg ?\<sigma> v) \<subseteq> (ftv_env (esubst ?\<sigma> E) - fset As) \<union> ftv (tsubst ?\<sigma> C)"
        proof
          assume "v \<in> ftv_env E - fset As"
          then have "v \<in> ftv_env E" by blast
          with S(1) vE have "ftv (vimg ?\<sigma> v) \<subseteq> ftv_env (esubst ?\<sigma> E)" by (rule ftv_vimg_esubst)
          with As' show ?thesis by blast
        next
          assume "v \<in> ftv C"
          with S(1) vC have "ftv (vimg ?\<sigma> v) \<subseteq> ftv (tsubst ?\<sigma> C)" by (rule ftv_vimg_tsubst)
          then show ?thesis by blast
        qed
      qed
      have eqX: "\<forall>v \<in> (ftv_env E - fset As) \<union> ftv C. vimg \<tau> v = tsubst ?\<tau>0 (vimg ?\<sigma> v)"
      proof
        fix v
        assume "v \<in> (ftv_env E - fset As) \<union> ftv C"
        then have "v \<in> fset V" using EV CV by blast
        then show "vimg \<tau> v = tsubst ?\<tau>0 (vimg ?\<sigma> v)" by (rule eqV)
      qed
      have m: "\<forall>v \<in> (ftv_env E - fset As) \<union> ftv C. vimg \<tau> v = tsubst \<mu> (vimg (?\<sigma> \<circ>\<^sub>s (\<theta>\<^sub>1 \<circ>\<^sub>s \<theta>\<^sub>2)) v)"
        by (rule mg_precompose[OF m0 sub eqX])
      have \<theta>eq: "?\<sigma> \<circ>\<^sub>s \<theta>\<^sub>1 \<circ>\<^sub>s \<theta>\<^sub>2 = ?\<sigma> \<circ>\<^sub>s (\<theta>\<^sub>1 \<circ>\<^sub>s \<theta>\<^sub>2)" by (rule scomp_assoc)
      have "r = Some (?\<sigma> \<circ>\<^sub>s \<theta>\<^sub>1 \<circ>\<^sub>s \<theta>\<^sub>2, V\<^sub>2)" using rr r2S by simp
      then have "r = Some (?\<sigma> \<circ>\<^sub>s (\<theta>\<^sub>1 \<circ>\<^sub>s \<theta>\<^sub>2), V\<^sub>2)" by (simp only: \<theta>eq)
      with v\<mu> m show ?thesis by blast
    qed
  qed
qed


text \<open>The case \<open>(M/x)\<cdot>N\<close> (not presented in the proof of the paper).  The type of \<open>x\<close> in the type
  of \<open>N\<close> may contain quantified variables; it is renamed first (note G39 of part 1).\<close>

lemma complete_Extn:
  assumes IHM: "complete_for M" and IHN: "complete_for N"
  shows "complete_for (Extn M x N)"
  unfolding complete_for_def
proof (intro allI impI)
  fix As E A V \<tau> r
  assume inv: "infer_inv As E A V" and v\<tau>: "valid_subst \<tau>" and As\<tau>: "\<forall>v \<in> fset As. v \<notin> svar \<tau>"
    and ty: "sforall_set As (esubst \<tau> E) \<triangleright> Extn M x N : tsubst \<tau> A"
    and run: "infer As E (Extn M x N) A V r"
  have vE: "valid_env E" and vA: "valid_ty A" and AsV: "fset As \<subseteq> fset V"
    and EV: "ftv_env E \<subseteq> fset V" and AV: "ftv A \<subseteq> fset V" and AsA: "\<forall>v \<in> fset As. v \<notin> ftv A"
    using inv by (simp_all add: infer_inv_def)
  let ?\<epsilon> = "sforall_set As (esubst \<tau> E)"
  from ty obtain A' C H where \<tau>A: "tsubst \<tau> A = TEnv (\<lbrace>x : A'\<rbrace> H)" and tM: "?\<epsilon> \<triangleright> M : A'"
    and tN: "?\<epsilon> \<triangleright> N : TEnv (\<lbrace>x : C\<rbrace> H)" and xH: "x |\<notin>| edom H"
    by (auto elim: sdtyping_ExtnE)
  have "valid_ty (tsubst \<tau> A)" using v\<tau> vA by (rule valid_tsubst)
  then have vxH: "valid_env (\<lbrace>x : A'\<rbrace> H)" unfolding \<tau>A by simp
  then have xpH: "x |\<in>| pvar (erow H)" and vA': "valid_ty A'" and vH: "valid_env H"
    by (simp_all add: valid_env_ext[OF xH])
  have As\<tau>A: "\<forall>v \<in> fset As. v \<notin> ftv (tsubst \<tau> A)"
    using ftv_tsubst_svar[of \<tau> A] As\<tau> AsA by blast
  have fxH: "ftv (tsubst \<tau> A) = ftv A' \<union> ftv_env H"
    unfolding \<tau>A by (simp add: ftv_env_ext[OF xH])
  have AsA': "\<forall>v \<in> fset As. v \<notin> ftv A'" and AsH: "\<forall>v \<in> fset As. v \<notin> ftv_env H"
    using As\<tau>A fxH by blast+
  obtain \<psi> where v\<psi>: "valid_subst \<psi>"
    and \<psi>\<epsilon>: "\<forall>\<epsilon>. fset As \<inter> Ftv_env \<epsilon> = {} \<longrightarrow> ssubst_env \<psi> \<epsilon> = \<epsilon>"
    and \<psi>U: "\<forall>U. (\<forall>u \<in> fset As. u \<notin> ftv U) \<longrightarrow> tsubst \<psi> U = U"
    and \<psi>C: "\<forall>C. \<forall>u \<in> fset As. u \<notin> ftv (tsubst \<psi> C)"
    and "\<forall>u. u \<notin> fset As \<longrightarrow> vimg \<psi> u = var_ty u"
    by (rule As_renaming)
  have F\<epsilon>: "fset As \<inter> Ftv_env ?\<epsilon> = {}" by (auto simp: Ftv_sforall_set)
  have \<psi>\<epsilon>': "ssubst_env \<psi> ?\<epsilon> = ?\<epsilon>" using \<psi>\<epsilon> F\<epsilon> by blast
  have "\<forall>u \<in> fset As. u \<notin> ftv (TEnv H)" using AsH by simp
  with \<psi>U have \<psi>H: "tsubst \<psi> (TEnv H) = TEnv H" by blast
  have e\<psi>H: "esubst \<psi> H = H" using \<psi>H by simp
  let ?C' = "tsubst \<psi> C"
  have e\<psi>: "esubst \<psi> (\<lbrace>x : C\<rbrace> H) = \<lbrace>x : ?C'\<rbrace> H" using esubst_ext[OF v\<psi> xpH, of C] e\<psi>H by simp
  have tN': "?\<epsilon> \<triangleright> N : TEnv (\<lbrace>x : ?C'\<rbrace> H)"
    using Lemma_8[OF tN v\<psi>] by (simp only: \<psi>\<epsilon>' tsubst_TEnv e\<psi>)
  have "valid_ty (TEnv (\<lbrace>x : ?C'\<rbrace> H))" using sdtyping_valid[OF tN'] by simp
  then have vC': "valid_ty ?C'" by (simp add: valid_env_ext[OF xH])
  have AsC': "\<forall>v \<in> fset As. v \<notin> ftv ?C'" using \<psi>C by blast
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
  have \<alpha>As: "Inl \<alpha> \<notin> fset As" and \<gamma>As: "Inl \<gamma> \<notin> fset As" and \<rho>As: "Inr \<rho> \<notin> fset As"
    using \<alpha> \<gamma> \<rho> AsV by auto
  let ?V' = "finsert (Inl \<alpha>) (finsert (Inl \<gamma>) (finsert (Inr \<rho>) V))"
  let ?g = "(fst \<tau>)(\<alpha> := A', \<gamma> := ?C')"
  let ?\<tau>1 = "(?g, (snd \<tau>)(\<rho> := H))"
  have v11: "valid_subst (?g, snd \<tau>)"
    by (rule valid_subst_fst[where S = "{\<alpha>, \<gamma>}", OF v\<tau>]) (use vA' vC' \<alpha>\<gamma> in auto)
  have H1: "edom H |\<inter>| pvar \<rho> = {||}" using xH px by (auto simp: fset_eq_iff)
  have H2: "pvar \<rho> |\<subseteq>| pvar (erow H)" using xpH px by simp
  have v1: "valid_subst ?\<tau>1" using valid_subst_snd_upd[OF v11 vH H1 H2] by simp
  have As1: "\<forall>v \<in> fset As. v \<notin> svar ?\<tau>1"
  proof -
    have "svar (?g, snd \<tau>) \<subseteq> svar \<tau> \<union> Inl ` {\<alpha>, \<gamma>} \<union> (\<Union>b \<in> {\<alpha>, \<gamma>}. ftv (?g b))"
      by (rule svar_fst_upd) auto
    then have s1: "svar (?g, snd \<tau>) \<subseteq> insert (Inl \<alpha>) (insert (Inl \<gamma>) (svar \<tau> \<union> ftv A' \<union> ftv ?C'))"
      using \<alpha>\<gamma> by auto
    have s2: "svar ?\<tau>1 \<subseteq> svar (?g, snd \<tau>) \<union> insert (Inr \<rho>) (ftv_env H)"
      using svar_snd_upd[of "(?g, snd \<tau>)" \<rho> H] by simp
    have "svar ?\<tau>1 \<subseteq> insert (Inr \<rho>) (insert (Inl \<alpha>) (insert (Inl \<gamma>) (svar \<tau> \<union> ftv A' \<union> ftv ?C' \<union> ftv_env H)))"
      using s1 s2 by blast
    then show ?thesis using As\<tau> \<alpha>As \<gamma>As \<rho>As AsA' AsC' AsH by blast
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
    and m1: "\<forall>v \<in> (ftv_env E - fset As) \<union> ftv (TVar \<alpha>). vimg ?\<tau>1 v = tsubst \<mu>\<^sub>1 (vimg \<theta>\<^sub>1 v)"
    by (rule complete_forD[OF IHM I(1) v1 As1 ty1 r1])
  let ?X1 = "(ftv_env E - fset As) \<union> ftv (TVar \<alpha>)"
  let ?X = "(ftv_env E - fset As) \<union> ftv A"
  let ?Z = "(ftv A \<union> {Inl \<gamma>, Inr \<rho>}) - ?X1"
  have res1: "infer_res As E (TVar \<alpha>) ?V' \<theta>\<^sub>1 V\<^sub>1" using r1[unfolded r1S] I(1) refl by (rule infer_res_Some)
  have v\<theta>1: "valid_subst \<theta>\<^sub>1" and VV1: "fset ?V' \<subseteq> fset V\<^sub>1" and s1V: "svar \<theta>\<^sub>1 \<subseteq> fset V\<^sub>1"
    and s1X: "svar \<theta>\<^sub>1 \<subseteq> ?X1 \<union> (fset V\<^sub>1 - fset ?V')"
    using res1 unfolding infer_res_def res_on_def by blast+
  have As\<theta>1: "\<forall>v \<in> fset As. v \<notin> svar \<theta>\<^sub>1" using res1 I(1) by (rule infer_res_As)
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
  have XZAs: "\<forall>v \<in> ?X1 \<union> ?Z. v \<notin> fset As" using AsA \<alpha>As \<gamma>As \<rho>As by auto
  have A\<tau>1: "\<forall>v \<in> ?X1 \<union> ?Z. \<forall>u \<in> fset As. u \<notin> ftv (vimg ?\<tau>1 v)"
    using XZAs As1 ftv_vimg_svar[of ?\<tau>1] by blast
  have A\<theta>1: "\<forall>v \<in> ?X1 \<union> ?Z. \<forall>u \<in> fset As. u \<notin> ftv (vimg \<theta>\<^sub>1 v)"
    using XZAs As\<theta>1 ftv_vimg_svar[of \<theta>\<^sub>1] by blast
  obtain \<mu>\<^sub>1'' where v\<mu>1'': "valid_subst \<mu>\<^sub>1''"
    and m1'': "\<forall>v \<in> ?X1 \<union> ?Z. vimg ?\<tau>1 v = tsubst \<mu>\<^sub>1'' (vimg \<theta>\<^sub>1 v)"
    and As\<mu>1'': "\<forall>u \<in> fset As. u \<notin> svar \<mu>\<^sub>1''"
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
      proof (cases "v \<in> fset As")
        case False
        with vE have "v \<in> ?X1 \<union> ?Z" by blast
        with m1'' have "vimg ?\<tau>1 v = tsubst \<mu>\<^sub>1'' (vimg \<theta>\<^sub>1 v)" by blast
        then show ?thesis by simp
      next
        case True
        have "v \<notin> sdom \<theta>\<^sub>1" using As\<theta>1 True sdom_subset_svar by blast
        then have t1: "vimg \<theta>\<^sub>1 v = var_ty v" by (simp add: in_sdom_vimg)
        have "v \<notin> sdom \<mu>\<^sub>1''" using As\<mu>1'' True sdom_subset_svar by blast
        then have t2: "vimg \<mu>\<^sub>1'' v = var_ty v" by (simp add: in_sdom_vimg)
        have "v \<notin> sdom ?\<tau>1" using As1 True sdom_subset_svar by blast
        then have t3: "vimg ?\<tau>1 v = var_ty v" by (simp add: in_sdom_vimg)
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
    and m2: "\<forall>w \<in> (ftv_env (esubst \<theta>\<^sub>1 E) - fset As) \<union> ftv (TEnv (\<lbrace>x : TVar \<gamma>\<rbrace> Env fmempty \<rho>)).
      vimg \<mu>\<^sub>1'' w = tsubst \<mu>\<^sub>2 (vimg \<theta>\<^sub>2 w)"
    by (rule complete_forD[OF IHN inv2 v\<mu>1'' As\<mu>1'' ty2 r2])
  let ?X2 = "(ftv_env (esubst \<theta>\<^sub>1 E) - fset As) \<union> ftv (TEnv (\<lbrace>x : TVar \<gamma>\<rbrace> Env fmempty \<rho>))"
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
      (\<forall>v \<in> (ftv_env E - fset As) \<union> ftv A. vimg \<tau> v = tsubst \<mu> (vimg \<theta> v))"
    by blast
qed


text \<open>Rule Comp after a type substitution \<open>\<theta>\<close> (the case \<open>M \<circ> N\<close> of Lemma 8): the variables quantified
  by the closure are renamed to fresh ones, outside a given finite set \<open>Y\<close> (note H18).\<close>

lemma Comp_typing_ren:
  assumes N: "\<epsilon> \<triangleright> N : TEnv H" and M: "closure H (Ftv_env \<epsilon>) \<triangleright> M : A" and v\<theta>: "valid_subst \<theta>"
    and Y: "finite Y"
  obtains \<theta>' where "valid_subst \<theta>'" and "\<forall>v. v \<notin> clos_vars H (Ftv_env \<epsilon>) \<longrightarrow> vimg \<theta>' v = vimg \<theta> v"
    and "\<forall>v \<in> clos_vars H (Ftv_env \<epsilon>). \<exists>w. vimg \<theta>' v = var_ty w \<and> w \<notin> Y"
    and "ssubst_env \<theta> \<epsilon> \<triangleright> N : TEnv (esubst \<theta>' H)"
    and "closure (esubst \<theta>' H) (Ftv_env (ssubst_env \<theta> \<epsilon>)) \<triangleright> M : tsubst \<theta> A"
proof -
  have vH: "valid_env H" using sdtyping_valid[OF N] by simp
  let ?Q = "clos_vars H (Ftv_env \<epsilon>)"
  let ?F' = "Ftv_env (ssubst_env \<theta> \<epsilon>)"
  define X where "X = ?F' \<union> ftv_env H \<union> svar \<theta> \<union> Y"
  have finX: "finite X" using Y finite_svar[OF v\<theta>] by (simp add: X_def)
  let ?\<theta>' = "ren_subst X ?Q \<theta>"
  have v': "valid_subst ?\<theta>'" using v\<theta> by (rule valid_ren_subst) simp
  have agree: "\<forall>v. v \<notin> ?Q \<longrightarrow> vimg ?\<theta>' v = vimg \<theta> v" by (simp add: vimg_ren_subst)
  have fresh: "\<forall>v \<in> ?Q. \<exists>w. vimg ?\<theta>' v = var_ty w \<and> w \<notin> Y"
  proof
    fix v
    assume vQ: "v \<in> ?Q"
    have "ren_var X v \<notin> X" using finX by (rule ren_var_notin)
    then show "\<exists>w. vimg ?\<theta>' v = var_ty w \<and> w \<notin> Y" using vQ by (auto simp: vimg_ren_subst X_def)
  qed
  have le: "closure (esubst ?\<theta>' H) ?F' \<preceq>\<^sub>e ssubst_env \<theta> (closure H (Ftv_env \<epsilon>))"
    by (rule closure_ren_subst_le[OF v\<theta> vH finX]) (auto simp: X_def)
  have e\<epsilon>: "ssubst_env ?\<theta>' \<epsilon> = ssubst_env \<theta> \<epsilon>"
  proof (rule ssubst_env_cong)
    show "sagree ?\<theta>' \<theta> (Ftv_env \<epsilon>)"
      unfolding sagree_vimg using agree by (auto simp: clos_vars_def)
  qed
  have N': "ssubst_env \<theta> \<epsilon> \<triangleright> N : TEnv (esubst ?\<theta>' H)"
    using Lemma_8[OF N v'] by (simp only: e\<epsilon> tsubst_TEnv)
  have M0: "ssubst_env \<theta> (closure H (Ftv_env \<epsilon>)) \<triangleright> M : tsubst \<theta> A" by (rule Lemma_8[OF M v\<theta>])
  have vH': "valid_env (esubst ?\<theta>' H)" using v' vH by (rule valid_esubst)
  have M': "closure (esubst ?\<theta>' H) ?F' \<triangleright> M : tsubst \<theta> A"
    using M0 le by (rule Lemma_3) (simp_all add: vH' tail_only_closure)
  show ?thesis using v' agree fresh N' M' by (rule that)
qed

text \<open>The case \<open>M \<circ> N\<close> (Theorem 9, case (3); note H20).  The intermediate type \<open>H\<close> of the typing
  may contain quantified variables; they are renamed first (note G39 of part 1).  After the first
  call, the variables of the images of \<open>\<tau>\<close> and of \<open>H\<close> are swapped out of the used set \<open>V\<^sub>1\<close> of the
  call, so that the substitution \<open>\<mu>\<^sub>1\<close> of the first call introduces no variable quantified by the
  second one.  Then \<open>\<forall>(\<rho>\<theta>\<^sub>1, (\<forall>\<nu>\<^sub>1\<dots>\<forall>\<nu>\<^sub>n.E)\<theta>\<^sub>1)\<mu>\<^sub>1 \<le> \<forall>(H, (\<forall>\<nu>\<^sub>1\<dots>\<forall>\<nu>\<^sub>n.E)\<tau>)\<close>
  (\<open>closure_ssubst_mono\<close>, notes H9 and H20), and Lemma 3 gives the typing of \<open>M\<close> for the second
  call.\<close>

lemma complete_Comp:
  assumes IHM: "complete_for M" and IHN: "complete_for N"
  shows "complete_for (Comp M N)"
  unfolding complete_for_def
proof (intro allI impI)
  fix As E B V \<tau> r
  assume inv: "infer_inv As E B V" and v\<tau>: "valid_subst \<tau>" and As\<tau>: "\<forall>v \<in> fset As. v \<notin> svar \<tau>"
    and ty: "sforall_set As (esubst \<tau> E) \<triangleright> Comp M N : tsubst \<tau> B" and run: "infer As E (Comp M N) B V r"
  have vE: "valid_env E" and vB: "valid_ty B" and AsV: "fset As \<subseteq> fset V"
    and EV: "ftv_env E \<subseteq> fset V" and BV: "ftv B \<subseteq> fset V" and AsB: "\<forall>v \<in> fset As. v \<notin> ftv B"
    using inv by (simp_all add: infer_inv_def)
  let ?\<epsilon> = "sforall_set As (esubst \<tau> E)"
  from ty obtain H0 where tN0: "?\<epsilon> \<triangleright> N : TEnv H0" and tM0: "closure H0 (Ftv_env ?\<epsilon>) \<triangleright> M : tsubst \<tau> B"
    by (auto elim: sdtyping_CompE)
  obtain \<psi> where v\<psi>: "valid_subst \<psi>"
    and \<psi>\<epsilon>: "\<forall>\<epsilon>. fset As \<inter> Ftv_env \<epsilon> = {} \<longrightarrow> ssubst_env \<psi> \<epsilon> = \<epsilon>"
    and \<psi>U: "\<forall>U. (\<forall>u \<in> fset As. u \<notin> ftv U) \<longrightarrow> tsubst \<psi> U = U"
    and \<psi>C: "\<forall>C. \<forall>u \<in> fset As. u \<notin> ftv (tsubst \<psi> C)"
    and "\<forall>u. u \<notin> fset As \<longrightarrow> vimg \<psi> u = var_ty u"
    by (rule As_renaming)
  have F\<epsilon>: "fset As \<inter> Ftv_env ?\<epsilon> = {}" by (auto simp: Ftv_sforall_set)
  have \<psi>\<epsilon>': "ssubst_env \<psi> ?\<epsilon> = ?\<epsilon>" using \<psi>\<epsilon> F\<epsilon> by blast
  have \<tau>B: "\<forall>u \<in> fset As. u \<notin> ftv (tsubst \<tau> B)" using ftv_tsubst_svar[of \<tau> B] As\<tau> AsB by blast
  have \<psi>B: "tsubst \<psi> (tsubst \<tau> B) = tsubst \<tau> B" using \<psi>U \<tau>B by blast
  obtain \<psi>' where v\<psi>': "valid_subst \<psi>'"
    and \<psi>'ag: "\<forall>v. v \<notin> clos_vars H0 (Ftv_env ?\<epsilon>) \<longrightarrow> vimg \<psi>' v = vimg \<psi> v"
    and \<psi>'fr: "\<forall>v \<in> clos_vars H0 (Ftv_env ?\<epsilon>). \<exists>w. vimg \<psi>' v = var_ty w \<and> w \<notin> fset As"
    and tNa: "ssubst_env \<psi> ?\<epsilon> \<triangleright> N : TEnv (esubst \<psi>' H0)"
    and tMa: "closure (esubst \<psi>' H0) (Ftv_env (ssubst_env \<psi> ?\<epsilon>)) \<triangleright> M : tsubst \<psi> (tsubst \<tau> B)"
    by (rule Comp_typing_ren[OF tN0 tM0 v\<psi> finite_fset])
  let ?H = "esubst \<psi>' H0"
  have tN: "?\<epsilon> \<triangleright> N : TEnv ?H" using tNa by (simp only: \<psi>\<epsilon>')
  have tM: "closure ?H (Ftv_env ?\<epsilon>) \<triangleright> M : tsubst \<tau> B" using tMa by (simp only: \<psi>\<epsilon>' \<psi>B)
  have HAs: "\<forall>u \<in> fset As. u \<notin> ftv_env ?H"
  proof (intro ballI notI)
    fix u
    assume u: "u \<in> fset As" and uH: "u \<in> ftv_env ?H"
    from uH obtain w where w: "w \<in> ftv_env H0" and uw: "u \<in> ftv (vimg \<psi>' w)" using ftv_esubst by blast
    show False
    proof (cases "w \<in> clos_vars H0 (Ftv_env ?\<epsilon>)")
      case True
      then obtain w' where "vimg \<psi>' w = var_ty w'" and "w' \<notin> fset As" using \<psi>'fr by blast
      with uw u show False by simp
    next
      case False
      then have "vimg \<psi>' w = vimg \<psi> w" using \<psi>'ag by blast
      moreover have "u \<notin> ftv (tsubst \<psi> (var_ty w))" using \<psi>C u by blast
      ultimately show False using uw by simp
    qed
  qed
  obtain \<rho>\<^sub>1 r1 where \<rho>1: "Inr \<rho>\<^sub>1 |\<notin>| V" and p\<rho>1: "pvar \<rho>\<^sub>1 = {||}"
    and r1: "infer As E N (TEnv (Env fmempty \<rho>\<^sub>1)) (finsert (Inr \<rho>\<^sub>1) V) r1"
    and "r1 = None \<longrightarrow> r = None"
    and cont: "\<forall>\<theta>\<^sub>1 V\<^sub>1. r1 = Some (\<theta>\<^sub>1, V\<^sub>1) \<longrightarrow> (\<exists>r2. infer (comp_qvars As E \<theta>\<^sub>1 \<rho>\<^sub>1) (snd \<theta>\<^sub>1 \<rho>\<^sub>1) M (tsubst \<theta>\<^sub>1 B) V\<^sub>1 r2 \<and>
       r = map_option (\<lambda>(\<theta>\<^sub>2, V\<^sub>2). (\<theta>\<^sub>1 \<circ>\<^sub>s \<theta>\<^sub>2, V\<^sub>2)) r2)"
    using run by (rule infer_CompE_gen)
  note I = Comp_inv[OF inv \<rho>1 p\<rho>1]
  have \<rho>1As: "Inr \<rho>\<^sub>1 \<notin> fset As" using \<rho>1 AsV by auto
  have \<rho>1E: "Inr \<rho>\<^sub>1 \<notin> ftv_env E" and \<rho>1B: "Inr \<rho>\<^sub>1 \<notin> ftv B" using \<rho>1 EV BV by auto
  have vH: "valid_env ?H" using sdtyping_valid[OF tN] by simp
  text \<open>The first call, for \<open>\<tau>\<close> extended by \<open>\<rho>\<^sub>1 \<mapsto> G\<close>, for any typing of \<open>N\<close> with type \<open>G\<close>.\<close>
  have first: "\<exists>\<theta>\<^sub>1 V\<^sub>1 \<mu>\<^sub>1. r1 = Some (\<theta>\<^sub>1, V\<^sub>1) \<and> valid_subst \<mu>\<^sub>1 \<and>
      (\<forall>v \<in> (ftv_env E - fset As) \<union> ftv (TEnv (Env fmempty \<rho>\<^sub>1)).
        vimg (fst \<tau>', (snd \<tau>')(\<rho>\<^sub>1 := G)) v = tsubst \<mu>\<^sub>1 (vimg \<theta>\<^sub>1 v))"
    if v\<tau>': "valid_subst \<tau>'" and As\<tau>': "\<forall>v \<in> fset As. v \<notin> svar \<tau>'" and vG: "valid_env G"
      and GAs: "\<forall>u \<in> fset As. u \<notin> ftv_env G"
      and tyG: "sforall_set As (esubst \<tau>' E) \<triangleright> N : TEnv G" for \<tau>' G
  proof -
    let ?\<tau>1 = "(fst \<tau>', (snd \<tau>')(\<rho>\<^sub>1 := G))"
    have G1: "edom G |\<inter>| pvar \<rho>\<^sub>1 = {||}" using p\<rho>1 by simp
    have G2: "pvar \<rho>\<^sub>1 |\<subseteq>| pvar (erow G)" using p\<rho>1 by simp
    have v1: "valid_subst ?\<tau>1" using valid_subst_snd_upd[OF v\<tau>' vG G1 G2] by simp
    have As1: "\<forall>v \<in> fset As. v \<notin> svar ?\<tau>1"
      using svar_snd_upd[of \<tau>' \<rho>\<^sub>1 G] As\<tau>' GAs \<rho>1As by blast
    have eE: "esubst ?\<tau>1 E = esubst \<tau>' E"
    proof (rule sagree_esubst, intro ballI)
      fix w
      assume "w \<in> ftv_env E"
      then have "w \<noteq> Inr \<rho>\<^sub>1" using \<rho>1E by blast
      then show "vimg ?\<tau>1 w = vimg \<tau>' w" by (cases w) auto
    qed
    have ty1: "sforall_set As (esubst ?\<tau>1 E) \<triangleright> N : tsubst ?\<tau>1 (TEnv (Env fmempty \<rho>\<^sub>1))"
      using tyG by (simp add: eE)
    show ?thesis by (rule complete_forD[OF IHN I(1) v1 As1 ty1 r1]) blast
  qed
  obtain \<theta>\<^sub>1 V\<^sub>1 where r1S: "r1 = Some (\<theta>\<^sub>1, V\<^sub>1)"
    using first[OF v\<tau> As\<tau> vH HAs tN] by blast
  from cont r1S obtain r2 where r2: "infer (comp_qvars As E \<theta>\<^sub>1 \<rho>\<^sub>1) (snd \<theta>\<^sub>1 \<rho>\<^sub>1) M (tsubst \<theta>\<^sub>1 B) V\<^sub>1 r2"
    and rr: "r = map_option (\<lambda>(\<theta>\<^sub>2, V\<^sub>2). (\<theta>\<^sub>1 \<circ>\<^sub>s \<theta>\<^sub>2, V\<^sub>2)) r2"
    by blast
  have res1: "infer_res As E (TEnv (Env fmempty \<rho>\<^sub>1)) (finsert (Inr \<rho>\<^sub>1) V) \<theta>\<^sub>1 V\<^sub>1"
    using r1[unfolded r1S] I(1) refl by (rule infer_res_Some)
  have v\<theta>1: "valid_subst \<theta>\<^sub>1" and VV1: "fset (finsert (Inr \<rho>\<^sub>1) V) \<subseteq> fset V\<^sub>1" and s1V: "svar \<theta>\<^sub>1 \<subseteq> fset V\<^sub>1"
    and s1X: "svar \<theta>\<^sub>1 \<subseteq> ((ftv_env E - fset As) \<union> ftv (TEnv (Env fmempty \<rho>\<^sub>1))) \<union>
      (fset V\<^sub>1 - fset (finsert (Inr \<rho>\<^sub>1) V))"
    using res1 unfolding infer_res_def res_on_def by blast+
  have As1: "\<forall>v \<in> fset As. v \<notin> svar \<theta>\<^sub>1" using res1 I(1) by (rule infer_res_As)
  text \<open>The swap of the variables of the images of \<open>\<tau>\<close> and of \<open>H\<close> that are in \<open>V\<^sub>1\<close>.\<close>
  define Q where "Q = Ftv_env ?\<epsilon> \<union> ftv (tsubst \<tau> B) \<union> ftv_env ?H"
  have finQ: "finite Q" by (simp add: Q_def)
  have QAs: "Q \<inter> fset As = {}" using \<tau>B HAs by (auto simp: Q_def Ftv_sforall_set)
  define S where "S = Abs_fset (Q \<inter> fset V\<^sub>1)"
  have fS: "fset S = Q \<inter> fset V\<^sub>1" using finQ by (simp add: S_def Abs_fset_inverse)
  define Z where "Z = Q \<union> fset V\<^sub>1 \<union> fset As"
  have finZ: "finite Z" using finQ by (simp add: Z_def)
  obtain \<pi> where v\<pi>: "valid_subst \<pi>" and \<pi>\<pi>: "\<pi> \<circ>\<^sub>s \<pi> = id_subst"
    and out: "\<forall>w \<in> fset S. \<exists>w'. vimg \<pi> w = var_ty w' \<and> w' \<notin> Z \<union> fset S"
    and keep: "\<forall>w \<in> Z. w \<notin> fset S \<longrightarrow> vimg \<pi> w = var_ty w"
    and s\<pi>: "svar \<pi> \<subseteq> fset S \<union> - (Z \<union> fset S)"
    by (rule swap_subst[OF finZ])
  have As\<pi>: "\<forall>v \<in> fset As. v \<notin> svar \<pi>" using s\<pi> fS QAs by (auto simp: Z_def)
  have QZ: "Q \<subseteq> Z" and V1Z: "fset V\<^sub>1 \<subseteq> Z" by (auto simp: Z_def)
  have QV1: "Q \<inter> fset V\<^sub>1 \<subseteq> fset S" by (simp add: fS)
  note SO = swap_ftv_out[OF out keep QZ V1Z QV1]
  let ?\<tau>' = "\<tau> \<circ>\<^sub>s \<pi>"
  have v\<tau>': "valid_subst ?\<tau>'" using v\<tau> v\<pi> by (rule valid_scomp)
  have As\<tau>': "\<forall>v \<in> fset As. v \<notin> svar ?\<tau>'" using As\<tau> As\<pi> by (rule svar_scomp_As)
  have \<epsilon>': "ssubst_env \<pi> ?\<epsilon> = sforall_set As (esubst ?\<tau>' E)"
    by (simp add: ssubst_sforall_set[OF As\<pi>] esubst_scomp)
  obtain \<pi>' where v\<pi>': "valid_subst \<pi>'"
    and \<pi>'ag: "\<forall>v. v \<notin> clos_vars ?H (Ftv_env ?\<epsilon>) \<longrightarrow> vimg \<pi>' v = vimg \<pi> v"
    and \<pi>'fr: "\<forall>v \<in> clos_vars ?H (Ftv_env ?\<epsilon>). \<exists>w. vimg \<pi>' v = var_ty w \<and> w \<notin> fset V\<^sub>1"
    and tNb: "ssubst_env \<pi> ?\<epsilon> \<triangleright> N : TEnv (esubst \<pi>' ?H)"
    and tMb: "closure (esubst \<pi>' ?H) (Ftv_env (ssubst_env \<pi> ?\<epsilon>)) \<triangleright> M : tsubst \<pi> (tsubst \<tau> B)"
    by (rule Comp_typing_ren[OF tN tM v\<pi> finite_fset])
  let ?H' = "esubst \<pi>' ?H"
  let ?\<epsilon>' = "sforall_set As (esubst ?\<tau>' E)"
  have tN': "?\<epsilon>' \<triangleright> N : TEnv ?H'" using tNb by (simp only: \<epsilon>')
  have tM': "closure ?H' (Ftv_env ?\<epsilon>') \<triangleright> M : tsubst ?\<tau>' B" using tMb by (simp only: \<epsilon>' tsubst_scomp)
  have H'V1: "ftv_env ?H' \<inter> fset V\<^sub>1 = {}"
  proof -
    have "ftv (vimg \<pi>' w) \<inter> fset V\<^sub>1 = {}" if w: "w \<in> ftv_env ?H" for w
    proof (cases "w \<in> clos_vars ?H (Ftv_env ?\<epsilon>)")
      case True
      then obtain w' where "vimg \<pi>' w = var_ty w'" and "w' \<notin> fset V\<^sub>1" using \<pi>'fr by blast
      then show ?thesis by simp
    next
      case False
      then have "vimg \<pi>' w = vimg \<pi> w" using \<pi>'ag by blast
      moreover have "ftv (tsubst \<pi> (var_ty w)) \<inter> fset V\<^sub>1 = {}"
        by (rule SO(1)) (use w in \<open>simp add: Q_def\<close>)
      ultimately show ?thesis by simp
    qed
    then show ?thesis using ftv_esubst[of \<pi>' ?H] by blast
  qed
  have H'As: "\<forall>u \<in> fset As. u \<notin> ftv_env ?H'"
  proof -
    have "ftv (vimg \<pi>' w) \<inter> fset As = {}" if w: "w \<in> ftv_env ?H" for w
    proof (cases "w \<in> clos_vars ?H (Ftv_env ?\<epsilon>)")
      case True
      then obtain w' where "vimg \<pi>' w = var_ty w'" and "w' \<notin> fset V\<^sub>1" using \<pi>'fr by blast
      then show ?thesis using AsV VV1 by auto
    next
      case False
      then have "vimg \<pi>' w = vimg \<pi> w" using \<pi>'ag by blast
      moreover have "ftv (vimg \<pi> w) \<subseteq> insert w (svar \<pi>)" by (rule ftv_vimg_svar)
      moreover have "w \<notin> fset As" using w HAs by blast
      ultimately show ?thesis using As\<pi> by auto
    qed
    then show ?thesis using ftv_esubst[of \<pi>' ?H] by blast
  qed
  let ?X = "(ftv_env E - fset As) \<union> ftv B"
  have \<tau>'X: "ftv (vimg ?\<tau>' u) \<inter> fset V\<^sub>1 = {}" if u: "u \<in> ?X" for u
  proof -
    have "ftv (vimg \<tau> u) \<subseteq> Q"
    proof (cases "u \<in> ftv B")
      case True
      have "ftv (vimg \<tau> u) \<subseteq> ftv (tsubst \<tau> B)" using v\<tau> vB True by (rule ftv_vimg_tsubst)
      then show ?thesis by (auto simp: Q_def)
    next
      case False
      with u have uE: "u \<in> ftv_env E" "u \<notin> fset As" by auto
      have "ftv (vimg \<tau> u) \<subseteq> ftv_env (esubst \<tau> E)" using v\<tau> vE uE(1) by (rule ftv_vimg_esubst)
      moreover have "ftv (vimg \<tau> u) \<inter> fset As = {}" using ftv_vimg_svar[of \<tau> u] As\<tau> uE(2) by blast
      ultimately show ?thesis by (auto simp: Q_def Ftv_sforall_set)
    qed
    then have "ftv (tsubst \<pi> (vimg \<tau> u)) \<inter> fset V\<^sub>1 = {}" by (rule SO(1))
    then show ?thesis by simp
  qed
  text \<open>The first call again, for \<open>\<tau>\<close> followed by the swap.\<close>
  have vH': "valid_env ?H'" using sdtyping_valid[OF tN'] by simp
  from first[OF v\<tau>' As\<tau>' vH' H'As tN'] obtain \<mu>\<^sub>1 where v\<mu>1: "valid_subst \<mu>\<^sub>1"
    and m1: "\<forall>v \<in> (ftv_env E - fset As) \<union> ftv (TEnv (Env fmempty \<rho>\<^sub>1)).
      vimg (fst ?\<tau>', (snd ?\<tau>')(\<rho>\<^sub>1 := ?H')) v = tsubst \<mu>\<^sub>1 (vimg \<theta>\<^sub>1 v)"
    using r1S by auto
  let ?\<tau>1 = "(fst ?\<tau>', (snd ?\<tau>')(\<rho>\<^sub>1 := ?H'))"
  have vi1: "vimg ?\<tau>1 w = (if w = Inr \<rho>\<^sub>1 then TEnv ?H' else vimg ?\<tau>' w)" for w by (cases w) auto
  have v\<tau>1: "valid_subst ?\<tau>1"
  proof -
    have "edom ?H' |\<inter>| pvar \<rho>\<^sub>1 = {||}" and "pvar \<rho>\<^sub>1 |\<subseteq>| pvar (erow ?H')" using p\<rho>1 by simp_all
    then show ?thesis using valid_subst_snd_upd[OF v\<tau>' vH'] by simp
  qed
  let ?X1 = "(ftv_env E - fset As) \<union> ftv (TEnv (Env fmempty \<rho>\<^sub>1))"
  let ?Z1 = "ftv B - ?X1"
  have Z1: "\<forall>v \<in> ?Z1. v \<notin> svar \<theta>\<^sub>1"
  proof
    fix v
    assume v: "v \<in> ?Z1"
    then have "v \<in> fset V" using BV by blast
    with v s1X show "v \<notin> svar \<theta>\<^sub>1" by auto
  qed
  obtain \<mu>\<^sub>1' where v\<mu>1': "valid_subst \<mu>\<^sub>1'" and m1': "\<forall>v \<in> ?X1 \<union> ?Z1. vimg ?\<tau>1 v = tsubst \<mu>\<^sub>1' (vimg \<theta>\<^sub>1 v)"
    by (rule mg_extend[OF m1 Z1 v\<mu>1 v\<tau>1])
  have XAs: "\<forall>v \<in> ?X1 \<union> ?Z1. v \<notin> fset As" using AsB \<rho>1As by auto
  have A\<tau>1: "\<forall>v \<in> ?X1 \<union> ?Z1. \<forall>u \<in> fset As. u \<notin> ftv (vimg ?\<tau>1 v)"
  proof (intro ballI)
    fix v u
    assume v: "v \<in> ?X1 \<union> ?Z1" and u: "u \<in> fset As"
    show "u \<notin> ftv (vimg ?\<tau>1 v)"
    proof (cases "v = Inr \<rho>\<^sub>1")
      case True
      then show ?thesis using u H'As by (simp add: vi1)
    next
      case False
      then have "vimg ?\<tau>1 v = vimg ?\<tau>' v" by (simp add: vi1)
      moreover have "ftv (vimg ?\<tau>' v) \<subseteq> insert v (svar ?\<tau>')" by (rule ftv_vimg_svar)
      ultimately show ?thesis using u v XAs As\<tau>' by auto
    qed
  qed
  have A\<theta>1: "\<forall>v \<in> ?X1 \<union> ?Z1. \<forall>u \<in> fset As. u \<notin> ftv (vimg \<theta>\<^sub>1 v)"
    using XAs As1 ftv_vimg_svar[of \<theta>\<^sub>1] by blast
  obtain \<mu>\<^sub>1'' where v\<mu>1'': "valid_subst \<mu>\<^sub>1''"
    and m1'': "\<forall>v \<in> ?X1 \<union> ?Z1. vimg ?\<tau>1 v = tsubst \<mu>\<^sub>1'' (vimg \<theta>\<^sub>1 v)"
    and As\<mu>1'': "\<forall>u \<in> fset As. u \<notin> svar \<mu>\<^sub>1''"
    and id1: "\<forall>w. w \<notin> (\<Union>v \<in> ?X1 \<union> ?Z1. ftv (vimg \<theta>\<^sub>1 v)) \<longrightarrow> vimg \<mu>\<^sub>1'' w = var_ty w"
    by (rule mg_restrict[OF m1' v\<mu>1' v\<theta>1 A\<tau>1 A\<theta>1])
  text \<open>The context and the type of the second call.\<close>
  let ?H1 = "snd \<theta>\<^sub>1 \<rho>\<^sub>1"
  let ?Bs = "comp_qvars As E \<theta>\<^sub>1 \<rho>\<^sub>1"
  let ?F1 = "ftv_env (esubst \<theta>\<^sub>1 E) - fset As"
  have \<rho>1X: "Inr \<rho>\<^sub>1 \<in> ?X1" by simp
  have eH: "esubst \<mu>\<^sub>1'' ?H1 = ?H'"
  proof -
    have "vimg ?\<tau>1 (Inr \<rho>\<^sub>1) = tsubst \<mu>\<^sub>1'' (vimg \<theta>\<^sub>1 (Inr \<rho>\<^sub>1))" using m1'' \<rho>1X by blast
    then show ?thesis by (simp add: vi1)
  qed
  have eE: "esubst \<mu>\<^sub>1'' (esubst \<theta>\<^sub>1 E) = esubst ?\<tau>' E"
  proof -
    have "esubst \<mu>\<^sub>1'' (esubst \<theta>\<^sub>1 E) = esubst (\<theta>\<^sub>1 \<circ>\<^sub>s \<mu>\<^sub>1'') E" by (simp add: esubst_scomp)
    also have "\<dots> = esubst ?\<tau>' E"
    proof (rule sagree_esubst, intro ballI)
      fix v
      assume vE: "v \<in> ftv_env E"
      show "vimg (\<theta>\<^sub>1 \<circ>\<^sub>s \<mu>\<^sub>1'') v = vimg ?\<tau>' v"
      proof (cases "v \<in> fset As")
        case False
        with vE have vX: "v \<in> ?X1 \<union> ?Z1" by blast
        have "v \<noteq> Inr \<rho>\<^sub>1" using vE \<rho>1E by blast
        then have e1: "vimg ?\<tau>1 v = vimg ?\<tau>' v" by (simp add: vi1)
        have "vimg ?\<tau>1 v = tsubst \<mu>\<^sub>1'' (vimg \<theta>\<^sub>1 v)" using m1'' vX by blast
        with e1 show ?thesis by simp
      next
        case True
        have "v \<notin> sdom \<theta>\<^sub>1" using As1 True sdom_subset_svar by blast
        then have t1: "vimg \<theta>\<^sub>1 v = var_ty v" by (simp add: in_sdom_vimg)
        have "v \<notin> sdom \<mu>\<^sub>1''" using As\<mu>1'' True sdom_subset_svar by blast
        then have t2: "vimg \<mu>\<^sub>1'' v = var_ty v" by (simp add: in_sdom_vimg)
        have "v \<notin> sdom ?\<tau>'" using As\<tau>' True sdom_subset_svar by blast
        then have t3: "vimg ?\<tau>' v = var_ty v" by (simp add: in_sdom_vimg)
        show ?thesis using t1 t2 t3 by simp
      qed
    qed
    finally show ?thesis .
  qed
  have eB: "tsubst \<mu>\<^sub>1'' (tsubst \<theta>\<^sub>1 B) = tsubst ?\<tau>' B"
  proof -
    have "tsubst \<mu>\<^sub>1'' (tsubst \<theta>\<^sub>1 B) = tsubst (\<theta>\<^sub>1 \<circ>\<^sub>s \<mu>\<^sub>1'') B" by (simp add: tsubst_scomp)
    also have "\<dots> = tsubst ?\<tau>' B"
    proof (rule sagree_tsubst, intro ballI)
      fix v
      assume vB: "v \<in> ftv B"
      then have vX: "v \<in> ?X1 \<union> ?Z1" by blast
      have "v \<noteq> Inr \<rho>\<^sub>1" using vB \<rho>1B by blast
      then have e1: "vimg ?\<tau>1 v = vimg ?\<tau>' v" by (simp add: vi1)
      have "vimg ?\<tau>1 v = tsubst \<mu>\<^sub>1'' (vimg \<theta>\<^sub>1 v)" using m1'' vX by blast
      with e1 show "vimg (\<theta>\<^sub>1 \<circ>\<^sub>s \<mu>\<^sub>1'') v = vimg ?\<tau>' v" by simp
    qed
    finally show ?thesis .
  qed
  have F\<epsilon>': "Ftv_env ?\<epsilon>' = ftv_env (esubst \<mu>\<^sub>1'' (esubst \<theta>\<^sub>1 E)) - fset As"
    by (simp only: Ftv_sforall_set eE)
  have vH1: "valid_env ?H1" using v\<theta>1 by (rule valid_substD(2))
  have vE1: "valid_env (esubst \<theta>\<^sub>1 E)" using v\<theta>1 vE by (rule valid_esubst)
  have mono: "ssubst_env \<mu>\<^sub>1'' (closure ?H1 ?F1) \<preceq>\<^sub>e closure (esubst \<mu>\<^sub>1'' ?H1) (Ftv_env ?\<epsilon>')"
  proof (rule closure_ssubst_mono[OF v\<mu>1'' vH1])
    fix v
    assume v: "v \<in> ?F1"
    have "ftv (vimg \<mu>\<^sub>1'' v) \<subseteq> ftv_env (esubst \<mu>\<^sub>1'' (esubst \<theta>\<^sub>1 E))"
      using v\<mu>1'' vE1 by (rule ftv_vimg_esubst) (use v in blast)
    moreover have "ftv (vimg \<mu>\<^sub>1'' v) \<inter> fset As = {}"
      using ftv_vimg_svar[of \<mu>\<^sub>1'' v] As\<mu>1'' v by blast
    ultimately show "ftv (vimg \<mu>\<^sub>1'' v) \<subseteq> Ftv_env ?\<epsilon>'" by (auto simp: F\<epsilon>')
  qed
  have tMs: "ssubst_env \<mu>\<^sub>1'' (closure ?H1 ?F1) \<triangleright> M : tsubst ?\<tau>' B"
  proof (rule Lemma_3)
    show "closure ?H' (Ftv_env ?\<epsilon>') \<triangleright> M : tsubst ?\<tau>' B" by (rule tM')
    show "ssubst_env \<mu>\<^sub>1'' (closure ?H1 ?F1) \<preceq>\<^sub>e closure ?H' (Ftv_env ?\<epsilon>')" using mono by (simp only: eH)
    show "valid_senv (ssubst_env \<mu>\<^sub>1'' (closure ?H1 ?F1))" using v\<mu>1'' vH1 by (simp add: valid_ssubst_env)
    show "tail_only (ssubst_env \<mu>\<^sub>1'' (closure ?H1 ?F1))" by (rule tail_only_ssubst) (rule tail_only_closure)
  qed
  have cl: "closure ?H1 ?F1 = sforall_set ?Bs ?H1" by (simp add: closure_sforall_set comp_qvars_def)
  let ?\<mu>2 = "snrestrict \<mu>\<^sub>1'' (fset ?Bs)"
  have v\<mu>2: "valid_subst ?\<mu>2" using v\<mu>1'' by (rule valid_snrestrict)
  have vim\<mu>2: "vimg ?\<mu>2 w = vimg \<mu>\<^sub>1'' w" if "w \<notin> fset ?Bs" for w
    using that by (auto simp: vimg_snrestrict in_sdom_vimg)
  have e2: "ssubst_env \<mu>\<^sub>1'' (sforall_set ?Bs ?H1) = ssubst_env ?\<mu>2 (sforall_set ?Bs ?H1)"
  proof (rule ssubst_env_cong)
    show "sagree \<mu>\<^sub>1'' ?\<mu>2 (Ftv_env (sforall_set ?Bs ?H1))"
      unfolding sagree_vimg using vim\<mu>2 by (auto simp: Ftv_sforall_set)
  qed
  have inv2: "infer_inv ?Bs ?H1 (tsubst \<theta>\<^sub>1 B) V\<^sub>1" using res1 by (rule I(2))
  have BsB: "\<forall>w \<in> fset ?Bs. w \<notin> ftv (tsubst \<theta>\<^sub>1 B)" using inv2 by (simp add: infer_inv_def)
  have BsV1: "fset ?Bs \<subseteq> fset V\<^sub>1" using inv2 by (simp add: infer_inv_def)
  have eB\<mu>2: "tsubst \<mu>\<^sub>1'' (tsubst \<theta>\<^sub>1 B) = tsubst ?\<mu>2 (tsubst \<theta>\<^sub>1 B)"
    by (rule sagree_tsubst) (use vim\<mu>2 BsB in auto)
  have Bs2: "\<forall>w \<in> fset ?Bs. w \<notin> svar ?\<mu>2"
  proof (intro ballI notI)
    fix w
    assume wB: "w \<in> fset ?Bs" and ws: "w \<in> svar ?\<mu>2"
    then obtain v where v: "v \<in> sdom ?\<mu>2" and wv: "w = v \<or> w \<in> ftv (vimg ?\<mu>2 v)"
      by (auto simp: svar_def)
    have vB: "v \<notin> fset ?Bs" and vd: "v \<in> sdom \<mu>\<^sub>1''" using v by (auto simp: sdom_snrestrict)
    have wv': "w \<in> ftv (vimg \<mu>\<^sub>1'' v)" using wv wB vB vim\<mu>2[OF vB] by auto
    have "v \<in> (\<Union>u \<in> ?X1 \<union> ?Z1. ftv (vimg \<theta>\<^sub>1 u))"
    proof (rule ccontr)
      assume "v \<notin> (\<Union>u \<in> ?X1 \<union> ?Z1. ftv (vimg \<theta>\<^sub>1 u))"
      with id1 have "vimg \<mu>\<^sub>1'' v = var_ty v" by blast
      with vd show False by (simp add: in_sdom_vimg)
    qed
    then obtain u where u: "u \<in> ?X1 \<union> ?Z1" and vu: "v \<in> ftv (vimg \<theta>\<^sub>1 u)" by blast
    have e\<tau>1: "vimg ?\<tau>1 u = tsubst \<mu>\<^sub>1'' (vimg \<theta>\<^sub>1 u)" using m1'' u by blast
    have "ftv (vimg \<mu>\<^sub>1'' v) \<subseteq> ftv (vimg ?\<tau>1 u)"
      unfolding e\<tau>1 using v\<mu>1'' valid_vimg[OF v\<theta>1] vu by (rule ftv_vimg_tsubst)
    then have w\<tau>1: "w \<in> ftv (vimg ?\<tau>1 u)" using wv' by blast
    have "ftv (vimg ?\<tau>1 u) \<inter> fset V\<^sub>1 = {}"
    proof (cases "u = Inr \<rho>\<^sub>1")
      case True
      then show ?thesis using H'V1 by (simp add: vi1)
    next
      case False
      then have "vimg ?\<tau>1 u = vimg ?\<tau>' u" by (simp add: vi1)
      moreover have "u \<in> ?X" using u False by auto
      ultimately show ?thesis using \<tau>'X by simp
    qed
    with w\<tau>1 wB BsV1 show False by blast
  qed
  have ty2: "sforall_set ?Bs (esubst ?\<mu>2 ?H1) \<triangleright> M : tsubst ?\<mu>2 (tsubst \<theta>\<^sub>1 B)"
  proof -
    have "ssubst_env ?\<mu>2 (sforall_set ?Bs ?H1) \<triangleright> M : tsubst ?\<mu>2 (tsubst \<theta>\<^sub>1 B)"
      using tMs by (simp only: cl e2 eB\<mu>2 eB[symmetric])
    then show ?thesis by (simp only: ssubst_sforall_set[OF Bs2])
  qed
  obtain \<theta>\<^sub>2 V\<^sub>2 \<mu>\<^sub>3 where r2S: "r2 = Some (\<theta>\<^sub>2, V\<^sub>2)" and v\<mu>3: "valid_subst \<mu>\<^sub>3"
    and m3: "\<forall>w \<in> (ftv_env ?H1 - fset ?Bs) \<union> ftv (tsubst \<theta>\<^sub>1 B). vimg ?\<mu>2 w = tsubst \<mu>\<^sub>3 (vimg \<theta>\<^sub>2 w)"
    by (rule complete_forD[OF IHM inv2 v\<mu>2 Bs2 ty2 r2])
  let ?X2 = "(ftv_env ?H1 - fset ?Bs) \<union> ftv (tsubst \<theta>\<^sub>1 B)"
  have res2: "infer_res ?Bs ?H1 (tsubst \<theta>\<^sub>1 B) V\<^sub>1 \<theta>\<^sub>2 V\<^sub>2"
    using r2[unfolded r2S] inv2 refl by (rule infer_res_Some)
  have s2X: "svar \<theta>\<^sub>2 \<subseteq> ?X2 \<union> (fset V\<^sub>2 - fset V\<^sub>1)" using res2 by (simp add: infer_res_def res_on_def)
  have m2': "\<forall>w \<in> ?X2. vimg \<mu>\<^sub>1'' w = tsubst \<mu>\<^sub>3 (vimg \<theta>\<^sub>2 w)"
  proof
    fix w
    assume w: "w \<in> ?X2"
    then have "w \<notin> fset ?Bs" using BsB by auto
    then have "vimg \<mu>\<^sub>1'' w = vimg ?\<mu>2 w" by (simp add: vim\<mu>2)
    also have "\<dots> = tsubst \<mu>\<^sub>3 (vimg \<theta>\<^sub>2 w)" using m3 w by blast
    finally show "vimg \<mu>\<^sub>1'' w = tsubst \<mu>\<^sub>3 (vimg \<theta>\<^sub>2 w)" .
  qed
  have m1X: "\<forall>v \<in> ?X. vimg ?\<tau>' v = tsubst \<mu>\<^sub>1'' (vimg \<theta>\<^sub>1 v)"
  proof
    fix v
    assume v: "v \<in> ?X"
    then have vX: "v \<in> ?X1 \<union> ?Z1" by auto
    have "v \<noteq> Inr \<rho>\<^sub>1" using v \<rho>1E \<rho>1B by auto
    then have "vimg ?\<tau>1 v = vimg ?\<tau>' v" by (simp add: vi1)
    moreover have "vimg ?\<tau>1 v = tsubst \<mu>\<^sub>1'' (vimg \<theta>\<^sub>1 v)" using m1'' vX by blast
    ultimately show "vimg ?\<tau>' v = tsubst \<mu>\<^sub>1'' (vimg \<theta>\<^sub>1 v)" by simp
  qed
  have cover: "\<forall>v \<in> ?X. \<forall>w \<in> ftv (vimg \<theta>\<^sub>1 v). w \<in> ?X2 \<or> w \<notin> svar \<theta>\<^sub>2"
  proof (intro ballI)
    fix v w
    assume v: "v \<in> ?X" and w: "w \<in> ftv (vimg \<theta>\<^sub>1 v)"
    have "v \<in> fset V" using v EV BV by blast
    moreover have "ftv (vimg \<theta>\<^sub>1 v) \<subseteq> insert v (svar \<theta>\<^sub>1)" by (rule ftv_vimg_svar)
    ultimately have "w \<in> fset V\<^sub>1" using w VV1 s1V by auto
    then show "w \<in> ?X2 \<or> w \<notin> svar \<theta>\<^sub>2" using s2X by blast
  qed
  obtain \<mu> where v\<mu>: "valid_subst \<mu>" and m: "\<forall>v \<in> ?X. vimg ?\<tau>' v = tsubst \<mu> (vimg (\<theta>\<^sub>1 \<circ>\<^sub>s \<theta>\<^sub>2) v)"
    by (rule mg_compose[OF m1X m2' cover v\<mu>1'' v\<mu>3])
  have fin: "\<forall>v \<in> ?X. vimg \<tau> v = tsubst (\<mu> \<circ>\<^sub>s \<pi>) (vimg (\<theta>\<^sub>1 \<circ>\<^sub>s \<theta>\<^sub>2) v)"
  proof
    fix v
    assume v: "v \<in> ?X"
    have "vimg \<tau> v = tsubst \<pi> (tsubst \<pi> (vimg \<tau> v))" using swap_involutive(1)[OF \<pi>\<pi>] by simp
    also have "\<dots> = tsubst \<pi> (vimg ?\<tau>' v)" by simp
    also have "\<dots> = tsubst \<pi> (tsubst \<mu> (vimg (\<theta>\<^sub>1 \<circ>\<^sub>s \<theta>\<^sub>2) v))" using m v by simp
    also have "\<dots> = tsubst (\<mu> \<circ>\<^sub>s \<pi>) (vimg (\<theta>\<^sub>1 \<circ>\<^sub>s \<theta>\<^sub>2) v)" by (simp add: tsubst_scomp)
    finally show "vimg \<tau> v = tsubst (\<mu> \<circ>\<^sub>s \<pi>) (vimg (\<theta>\<^sub>1 \<circ>\<^sub>s \<theta>\<^sub>2) v)" .
  qed
  have "r = Some (\<theta>\<^sub>1 \<circ>\<^sub>s \<theta>\<^sub>2, V\<^sub>2)" using rr r2S by simp
  moreover have "valid_subst (\<mu> \<circ>\<^sub>s \<pi>)" using v\<mu> v\<pi> by (rule valid_scomp)
  ultimately show "\<exists>\<theta> V' \<mu>. r = Some (\<theta>, V') \<and> valid_subst \<mu> \<and>
      (\<forall>v \<in> (ftv_env E - fset As) \<union> ftv B. vimg \<tau> v = tsubst \<mu> (vimg \<theta> v))"
    using fin by blast
qed

subsection \<open>Theorem 9: the principal-typing theorem of infer for \<open>\<triangleright>\<close>\<close>

theorem complete_all: "complete_for M"
proof (induction M)
  case (Var x)
  show ?case by (rule complete_Var)
next
  case (Lam x M)
  then show ?case by (rule complete_Lam)
next
  case (App M N)
  then show ?case by (rule complete_App)
next
  case Id
  show ?case by (rule complete_Id)
next
  case (Comp M N)
  then show ?case by (rule complete_Comp)
next
  case (Extn M x N)
  then show ?case by (rule complete_Extn)
qed

text \<open>Theorem 9 (notes H20 and G39), for all terms: under the assumptions of Definition 25, if
  \<open>(\<forall>\<nu>\<^sub>1\<dots>\<forall>\<nu>\<^sub>n.E)\<tau> \<triangleright> M : A\<tau>\<close> and \<open>var(\<tau>)\<close> is disjoint from \<open>{\<nu>\<^sub>1, \<dots>, \<nu>\<^sub>n}\<close>, then infer terminates
  (Theorem 6), and every run succeeds with a substitution \<open>\<theta>\<close> such that \<open>\<tau> = \<theta>\<mu>\<close> on
  \<open>Ftv(\<forall>\<nu>\<^sub>1\<dots>\<forall>\<nu>\<^sub>n.E) \<union> Ftv(A)\<close> for some \<open>\<mu>\<close>.\<close>

theorem Theorem_9:
  assumes inv: "infer_inv As E A V" and v\<tau>: "valid_subst \<tau>"
    and As\<tau>: "\<forall>v \<in> fset As. v \<notin> svar \<tau>"
    and ty: "ssubst_env \<tau> (sforall_set As E) \<triangleright> M : tsubst \<tau> A"
  shows "\<exists>r. infer As E M A V r"
    and "infer As E M A V r \<Longrightarrow> \<exists>\<theta> V' \<mu>. r = Some (\<theta>, V') \<and> valid_subst \<mu> \<and>
      (\<forall>v \<in> (ftv_env E - fset As) \<union> ftv A. vimg \<tau> v = tsubst \<mu> (vimg \<theta> v))"
proof -
  show "\<exists>r. infer As E M A V r" using inv by (rule Theorem_6)
  have ty': "sforall_set As (esubst \<tau> E) \<triangleright> M : tsubst \<tau> A"
    using ty by (simp only: ssubst_sforall_set[OF As\<tau>])
  show "\<exists>\<theta> V' \<mu>. r = Some (\<theta>, V') \<and> valid_subst \<mu> \<and>
      (\<forall>v \<in> (ftv_env E - fset As) \<union> ftv A. vimg \<tau> v = tsubst \<mu> (vimg \<theta> v))"
    if run: "infer As E M A V r"
  proof -
    obtain \<theta> V' \<mu> where "r = Some (\<theta>, V')" and "valid_subst \<mu>"
      and "\<forall>v \<in> (ftv_env E - fset As) \<union> ftv A. vimg \<tau> v = tsubst \<mu> (vimg \<theta> v)"
      by (rule complete_forD[OF complete_all inv v\<tau> As\<tau> ty' run])
    then show ?thesis by blast
  qed
qed

text \<open>The second part of Theorem 9: if \<open>\<forall>\<nu>\<^sub>1\<dots>\<forall>\<nu>\<^sub>n.E \<triangleright> M : A\<close>, then infer terminates (Theorem 6),
  every run succeeds, and \<open>\<theta>\<mu>\<close> is the identity on \<open>Ftv(\<forall>\<nu>\<^sub>1\<dots>\<forall>\<nu>\<^sub>n.E) \<union> Ftv(A)\<close> for some \<open>\<mu>\<close>
  (\<open>\<tau>\<close> the identity).\<close>

corollary Theorem_9_id:
  assumes inv: "infer_inv As E A V" and ty: "sforall_set As E \<triangleright> M : A"
  shows "\<exists>r. infer As E M A V r"
    and "infer As E M A V r \<Longrightarrow> \<exists>\<theta> V' \<mu>. r = Some (\<theta>, V') \<and> valid_subst \<mu> \<and>
      (\<forall>v \<in> (ftv_env E - fset As) \<union> ftv A. tsubst \<mu> (vimg \<theta> v) = var_ty v)"
proof -
  show "\<exists>r. infer As E M A V r" using inv by (rule Theorem_6)
  show "\<exists>\<theta> V' \<mu>. r = Some (\<theta>, V') \<and> valid_subst \<mu> \<and>
      (\<forall>v \<in> (ftv_env E - fset As) \<union> ftv A. tsubst \<mu> (vimg \<theta> v) = var_ty v)"
    if run: "infer As E M A V r"
  proof -
    have As: "\<forall>v \<in> fset As. v \<notin> svar id_subst" by (simp add: svar_def sdom_def id_subst_def)
    have "ssubst_env id_subst (sforall_set As E) = sforall_set As E"
      by (rule ssubst_env_idle) (simp add: sdom_def id_subst_def)
    then have ty': "ssubst_env id_subst (sforall_set As E) \<triangleright> M : tsubst id_subst A" using ty by simp
    obtain \<theta> V' \<mu> where rS: "r = Some (\<theta>, V')" and v\<mu>: "valid_subst \<mu>"
      and m: "\<forall>v \<in> (ftv_env E - fset As) \<union> ftv A. vimg id_subst v = tsubst \<mu> (vimg \<theta> v)"
      using Theorem_9(2)[OF inv valid_id_subst As ty' run] by blast
    have "\<forall>v \<in> (ftv_env E - fset As) \<union> ftv A. tsubst \<mu> (vimg \<theta> v) = var_ty v"
    proof
      fix v
      assume "v \<in> (ftv_env E - fset As) \<union> ftv A"
      with m have "vimg id_subst v = tsubst \<mu> (vimg \<theta> v)" by blast
      then show "tsubst \<mu> (vimg \<theta> v) = var_ty v" by simp
    qed
    with rS v\<mu> show ?thesis by blast
  qed
qed

subsection \<open>Theorem 10: the principal-typing theorem of infer for \<open>\<turnstile>\<close>\<close>

text \<open>The collection of the quantifiers commutes with substitutions (the equation
  \<open>collect(\<Gamma>\<tau>) = (collect(\<Gamma>))\<tau>\<close> of the proof of Theorem 10, note H21): substitutions do not touch the
  bound variables, and collect renames only bound variables.\<close>

lemma qcollect_epsubst: "qcollect (epsubst \<theta> \<Gamma>) = ssubst_env \<theta> (qcollect \<Gamma>)"
proof (cases \<Gamma>)
  case (EP m T)
  let ?f = "\<lambda>x \<sigma>. srename (\<lambda>i. prod_encode (x, i)) (collect_ren x) \<sigma>"
  have k: "fmmap_keys ?f (fmmap (ssubst \<theta>) m ++\<^sub>f fmmap smono B) =
      fmmap (ssubst \<theta>) (fmmap_keys ?f m) ++\<^sub>f fmmap smono B" for B
    by (rule fmap_ext) (auto simp: ssubst_srename map_option_case split: option.splits)
  show ?thesis
  proof (cases T)
    case (PFree \<rho>)
    then show ?thesis using EP k by simp
  next
    case (PAll X)
    then show ?thesis using EP k[of fmempty] by simp
  qed
qed

text \<open>Theorem 10 (note H21), for all terms.  The hypothesis \<open>collect(\<Gamma>) = \<forall>\<nu>\<^sub>1\<dots>\<forall>\<nu>\<^sub>n.E\<close> up to
  renaming of the bound variables is used in the form \<open>\<forall>\<nu>\<^sub>1\<dots>\<forall>\<nu>\<^sub>n.E \<preceq>\<^sub>e collect(\<Gamma>)\<close>, which is what
  Lemma 3 needs (as in part 1).\<close>

theorem Theorem_10:
  assumes ty: "epsubst \<tau> \<Gamma> \<turnstile> M : ug (smono (tsubst \<tau> A))"
    and coll: "sforall_set As E \<preceq>\<^sub>e qcollect \<Gamma>"
    and inv: "infer_inv As E A V" and v\<tau>: "valid_subst \<tau>" and As\<tau>: "\<forall>v \<in> fset As. v \<notin> svar \<tau>"
  shows "\<exists>r. infer As E M A V r"
    and "infer As E M A V r \<Longrightarrow> \<exists>\<theta> V' \<mu>. r = Some (\<theta>, V') \<and> valid_subst \<mu> \<and>
      (\<forall>v \<in> (ftv_env E - fset As) \<union> ftv A. vimg \<tau> v = tsubst \<mu> (vimg \<theta> v))"
proof -
  have "qcollect (epsubst \<tau> \<Gamma>) \<triangleright> M : tsubst \<tau> A" using ty gen_inst_refl by (rule Lemma_6)
  then have t1: "ssubst_env \<tau> (qcollect \<Gamma>) \<triangleright> M : tsubst \<tau> A" by (simp only: qcollect_epsubst)
  have le: "ssubst_env \<tau> (sforall_set As E) \<preceq>\<^sub>e ssubst_env \<tau> (qcollect \<Gamma>)"
    using Lemma_2_gen[OF coll v\<tau>] by simp
  have vE: "valid_env E" and to: "tail_only (sforall_set As E)" using inv by (simp_all add: infer_inv_def)
  have vs: "valid_senv (ssubst_env \<tau> (sforall_set As E))" using v\<tau> vE by (simp add: valid_ssubst_env)
  have ts: "tail_only (ssubst_env \<tau> (sforall_set As E))" using to by (rule tail_only_ssubst)
  have "ssubst_env \<tau> (sforall_set As E) \<triangleright> M : tsubst \<tau> A" using t1 le vs ts by (rule Lemma_3)
  note T9 = Theorem_9[OF inv v\<tau> As\<tau> this]
  show "\<exists>r. infer As E M A V r" by (rule T9(1))
  show "\<exists>\<theta> V' \<mu>. r = Some (\<theta>, V') \<and> valid_subst \<mu> \<and>
      (\<forall>v \<in> (ftv_env E - fset As) \<union> ftv A. vimg \<tau> v = tsubst \<mu> (vimg \<theta> v))"
    if "infer As E M A V r"
    using that by (rule T9(2))
qed

end
