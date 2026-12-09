theory Infer_Examples
  imports Infer
begin

section \<open>Examples of the algorithm infer (Sections 5.2--5.4, part 2)\<close>

text \<open>
  The examples of \<^verbatim>\<open>md/5-2-revised2.md\<close> (note H17) and \<^verbatim>\<open>md/5-4-revised2.md\<close> (note H22), and
  the counterexample of note H18 (\<^verbatim>\<open>md/5-3-revised2.md\<close>).  In part 2, Theorem 9 holds for all
  terms, so infer types every typable input principally (\<open>infer_principal\<close>): if a valid
  substitution that touches no quantified variable gives a typing, then every run succeeds, its
  result is a typing (Theorem 7), and it is more general than every such typing (Theorem 9).
  \<^item> Examples (i) and (ii) of Section 5.2 (note H17): the typings are those of part 1, and the
    quantified set computed for the types of the call (1.2) is still \<open>{\<alpha>\<^sub>5}\<close>.  As in part 1, the
    intermediate and final substitutions of the paper's run are not formalized.
  \<^item> Without the renaming of its quantified variables, the closure does not commute with type
    substitutions (note H18).
  \<^item> The counterexamples of part 1 are typed principally (note H22): the term \<open>(w w) \<circ> x\<close> of note
    G39, its variant \<open>((id/a)\<cdot>id) \<circ> x\<close>, the let-expression of \<open>Theorem_9_fails_let\<close>, and the
    closed program \<open>Q\<close> of \<^verbatim>\<open>PRINCIPAL_TYPING.md\<close> (section 3.3).
\<close>

subsection \<open>Principal typings\<close>

text \<open>Theorems 7 and 9 together: if some valid substitution \<open>\<tau>\<close> with \<open>var(\<tau>) \<inter> {\<nu>\<^sub>1, \<dots>, \<nu>\<^sub>n} = \<emptyset>\<close>
  types the input, then every run of infer succeeds, its result \<open>\<theta>\<close> is a typing, and every such
  typing \<open>\<tau>'\<close> (valid, with \<open>var(\<tau>') \<inter> {\<nu>\<^sub>1, \<dots>, \<nu>\<^sub>n} = \<emptyset>\<close>) is \<open>\<theta>\<mu>\<close> on
  \<open>Ftv(\<forall>\<nu>\<^sub>1\<dots>\<forall>\<nu>\<^sub>n.E) \<union> Ftv(A)\<close> for some \<open>\<mu>\<close>.\<close>

corollary infer_principal:
  assumes inv: "infer_inv As E A V" and run: "infer As E M A V r"
    and v\<tau>: "valid_subst \<tau>" and As\<tau>: "\<forall>v \<in> fset As. v \<notin> svar \<tau>"
    and ty: "ssubst_env \<tau> (sforall_set As E) \<triangleright> M : tsubst \<tau> A"
  shows "\<exists>\<theta> V'. r = Some (\<theta>, V') \<and> ssubst_env \<theta> (sforall_set As E) \<triangleright> M : tsubst \<theta> A \<and>
    (\<forall>\<tau>'. valid_subst \<tau>' \<longrightarrow> (\<forall>v \<in> fset As. v \<notin> svar \<tau>') \<longrightarrow>
       ssubst_env \<tau>' (sforall_set As E) \<triangleright> M : tsubst \<tau>' A \<longrightarrow>
       (\<exists>\<mu>. valid_subst \<mu> \<and> (\<forall>v \<in> (ftv_env E - fset As) \<union> ftv A. vimg \<tau>' v = tsubst \<mu> (vimg \<theta> v))))"
proof -
  obtain \<theta> V' where rS: "r = Some (\<theta>, V')"
    using Theorem_9(2)[OF inv v\<tau> As\<tau> ty run] by blast
  have "ssubst_env \<theta> (sforall_set As E) \<triangleright> M : tsubst \<theta> A"
    using run[unfolded rS] inv by (rule Theorem_7)
  moreover have "\<exists>\<mu>. valid_subst \<mu> \<and> (\<forall>v \<in> (ftv_env E - fset As) \<union> ftv A. vimg \<tau>' v = tsubst \<mu> (vimg \<theta> v))"
    if "valid_subst \<tau>'" and "\<forall>v \<in> fset As. v \<notin> svar \<tau>'"
      and "ssubst_env \<tau>' (sforall_set As E) \<triangleright> M : tsubst \<tau>' A" for \<tau>'
    using Theorem_9(2)[OF inv that run] rS by auto
  ultimately show ?thesis using rS by blast
qed

subsection \<open>Facts\<close>

lemma Abs_fset_singleton: "Abs_fset {a} = {|a|}"
proof -
  have "fset {|a|} = {a}" by simp
  then show ?thesis by (metis fset_inverse)
qed

lemma sd_Var_mono: "valid_env E \<Longrightarrow> elookup E x = Some T \<Longrightarrow> smono_env E \<triangleright> Var x : T"
  by (rule sdtyping.Var[where \<phi> = id_subst]) simp_all

lemma sd_Id_mono: "valid_env E \<Longrightarrow> smono_env E \<triangleright> Id : TEnv E"
  using sdtyping.Id[of "smono_env E" id_subst] by simp

lemma sd_Lam_mono:
  assumes "smono_env (\<lbrace>x : A\<rbrace> E) \<triangleright> M : B" and "valid_ty C"
  shows "smono_env (\<lbrace>x : C\<rbrace> E) \<triangleright> Lam x M : A \<rightarrow> B"
proof -
  obtain m \<rho> where E: "E = Env m \<rho>" by (cases E)
  have "SE (fmupd x (smono A) (fmmap smono m)) (TFree \<rho>) \<triangleright> M : B"
    using assms(1) by (simp add: E fmmap_fmupd)
  then have "SE (fmupd x (smono C) (fmmap smono m)) (TFree \<rho>) \<triangleright> Lam x M : A \<rightarrow> B"
    by (rule sdtyping.Lam) (use assms(2) in simp_all)
  then show ?thesis by (simp add: E fmmap_fmupd)
qed

lemma sd_Extn':
  "\<epsilon> \<triangleright> M : A \<Longrightarrow> \<epsilon> \<triangleright> N : TEnv E \<Longrightarrow> E = \<lbrace>x : C\<rbrace> H \<Longrightarrow> x |\<notin>| edom H \<Longrightarrow>
    E' = \<lbrace>x : A\<rbrace> H \<Longrightarrow> \<epsilon> \<triangleright> Extn M x N : TEnv E'"
  using sdtyping.Extn by blast

text \<open>A variable that is not the tail of \<open>H\<close> occurs in one place of \<open>H\<close> if it occurs in the type
  of one binding and not in the others.\<close>

lemma one_place_bindI:
  assumes "elookup H x = Some A" and "v \<in> ftv A" and "v \<noteq> Inr (erow H)"
    and "\<And>y B. elookup H y = Some B \<Longrightarrow> y \<noteq> x \<Longrightarrow> v \<notin> ftv B"
  shows "one_place H v"
  unfolding one_place_def
proof (simp only: assms(3) if_False, intro ex1I[of _ x])
  show "\<exists>A. elookup H x = Some A \<and> v \<in> ftv A" using assms(1,2) by blast
  fix y
  assume "\<exists>B. elookup H y = Some B \<and> v \<in> ftv B"
  then show "y = x" using assms(4) by blast
qed

lemma sinsts_env_smono: "sinsts_env (smono_env E) = {E}"
  unfolding sinsts_env_def sinst_env_smono using valid_inst_id by blast

lemma ssubst_sforall_empty_var: "ssubst_env \<theta> (sforall_set {||} (Env fmempty \<rho>)) = smono_env (snd \<theta> \<rho>)"
  by (simp only: sforall_set_empty ssubst_env_smono esubst_var)

subsection \<open>Example (i) of Section 5.2\<close>

text \<open>Example (i): the term \<open>(f f) \<circ> ((\<lambda>f.id)(\<lambda>x.x))\<close>, for distinct \<open>f\<close> and \<open>x\<close>.  The typings
  that the example derives from the results of the calls, with \<open>PVar(\<rho>\<^sub>3) = {f, x}\<close> (note G34 of
  part 1), and the quantified set \<open>{\<alpha>\<^sub>5}\<close> of the call (1.2): the environment type variable
  \<open>\<rho>\<^sub>3\<close> of \<open>\<rho>\<^sub>1\<theta>\<close> is in the context, so it is not quantified (note H17).\<close>

context
  fixes f x :: var and \<gamma>\<^sub>1 \<gamma>\<^sub>2 \<alpha>\<^sub>5 \<alpha>\<^sub>8 :: tvar and \<rho>\<^sub>3 :: evar
  assumes fx: "f \<noteq> x" and p3: "pvar \<rho>\<^sub>3 = {|f, x|}"
begin

text \<open>The typing of the subterm \<open>(\<lambda>f.id)(\<lambda>x.x)\<close>, from the result of (1.1).\<close>

lemma example_5_2_i_N:
  "smono_env (\<lbrace>f : TVar \<gamma>\<^sub>1\<rbrace> \<lbrace>x : TVar \<gamma>\<^sub>2\<rbrace> Env fmempty \<rho>\<^sub>3) \<triangleright> App (Lam f Id) (Lam x (Var x)) :
     TEnv (\<lbrace>f : TVar \<alpha>\<^sub>5 \<rightarrow> TVar \<alpha>\<^sub>5\<rbrace> \<lbrace>x : TVar \<gamma>\<^sub>2\<rbrace> Env fmempty \<rho>\<^sub>3)"
proof -
  let ?E = "\<lbrace>x : TVar \<gamma>\<^sub>2\<rbrace> Env fmempty \<rho>\<^sub>3"
  have v1: "valid_env (\<lbrace>f : TVar \<alpha>\<^sub>5 \<rightarrow> TVar \<alpha>\<^sub>5\<rbrace> ?E)" using p3 by simp
  have tLf: "smono_env (\<lbrace>f : TVar \<gamma>\<^sub>1\<rbrace> ?E) \<triangleright> Lam f Id :
      (TVar \<alpha>\<^sub>5 \<rightarrow> TVar \<alpha>\<^sub>5) \<rightarrow> TEnv (\<lbrace>f : TVar \<alpha>\<^sub>5 \<rightarrow> TVar \<alpha>\<^sub>5\<rbrace> ?E)"
    by (rule sd_Lam_mono[OF sd_Id_mono[OF v1]]) simp
  let ?E' = "\<lbrace>f : TVar \<gamma>\<^sub>1\<rbrace> Env fmempty \<rho>\<^sub>3"
  have e: "\<lbrace>f : TVar \<gamma>\<^sub>1\<rbrace> ?E = \<lbrace>x : TVar \<gamma>\<^sub>2\<rbrace> ?E'" using fx by (rule env_ext_commute)
  have v2: "valid_env (\<lbrace>x : TVar \<alpha>\<^sub>5\<rbrace> ?E')" using p3 by simp
  have tVx: "smono_env (\<lbrace>x : TVar \<alpha>\<^sub>5\<rbrace> ?E') \<triangleright> Var x : TVar \<alpha>\<^sub>5" using v2 by (rule sd_Var_mono) simp
  have tLx: "smono_env (\<lbrace>f : TVar \<gamma>\<^sub>1\<rbrace> ?E) \<triangleright> Lam x (Var x) : TVar \<alpha>\<^sub>5 \<rightarrow> TVar \<alpha>\<^sub>5"
    unfolding e by (rule sd_Lam_mono[OF tVx]) simp
  show ?thesis using tLf tLx by (rule sdtyping.App)
qed

text \<open>The typing of the subterm \<open>f f\<close>, from the result of (1.2).\<close>

lemma example_5_2_i_ff:
  "sforall_set {|Inl \<alpha>\<^sub>5|} (\<lbrace>f : TVar \<alpha>\<^sub>5 \<rightarrow> TVar \<alpha>\<^sub>5\<rbrace> \<lbrace>x : TVar \<gamma>\<^sub>2\<rbrace> Env fmempty \<rho>\<^sub>3) \<triangleright> App (Var f) (Var f) :
     TVar \<alpha>\<^sub>8 \<rightarrow> TVar \<alpha>\<^sub>8"
proof -
  let ?H = "\<lbrace>f : TVar \<alpha>\<^sub>5 \<rightarrow> TVar \<alpha>\<^sub>5\<rbrace> \<lbrace>x : TVar \<gamma>\<^sub>2\<rbrace> Env fmempty \<rho>\<^sub>3"
  have vH: "valid_senv (sforall_set {|Inl \<alpha>\<^sub>5|} ?H)" using p3 by simp
  have tH: "tail_only (sforall_set {|Inl \<alpha>\<^sub>5|} ?H)" by (simp add: sforall_set_SE)
  have lk: "elookup (sinst_env (tsingle \<alpha>\<^sub>5 T) (sforall_set {|Inl \<alpha>\<^sub>5|} ?H)) f = Some (T \<rightarrow> T)" for T
    by (simp add: sinst_env_sforall_set elookup_esubst srestrict_def)
  have t1: "sforall_set {|Inl \<alpha>\<^sub>5|} ?H \<triangleright> Var f : (TVar \<alpha>\<^sub>8 \<rightarrow> TVar \<alpha>\<^sub>8) \<rightarrow> (TVar \<alpha>\<^sub>8 \<rightarrow> TVar \<alpha>\<^sub>8)"
    by (rule sdtyping.Var[OF vH tH valid_subst_inst lk]) (simp add: valid_tsingle_iff)
  have t2: "sforall_set {|Inl \<alpha>\<^sub>5|} ?H \<triangleright> Var f : TVar \<alpha>\<^sub>8 \<rightarrow> TVar \<alpha>\<^sub>8"
    by (rule sdtyping.Var[OF vH tH valid_subst_inst lk]) (simp add: valid_tsingle_iff)
  show ?thesis using t1 t2 by (rule sdtyping.App)
qed

lemma ftv_example_5_2_i:
  "ftv_env (\<lbrace>f : A\<rbrace> \<lbrace>x : B\<rbrace> Env fmempty \<rho>\<^sub>3) = ftv A \<union> ftv B \<union> {Inr \<rho>\<^sub>3}"
proof -
  have "f |\<notin>| edom (\<lbrace>x : B\<rbrace> Env fmempty \<rho>\<^sub>3)" using fx by simp
  then have "ftv_env (\<lbrace>f : A\<rbrace> \<lbrace>x : B\<rbrace> Env fmempty \<rho>\<^sub>3) = ftv A \<union> ftv_env (\<lbrace>x : B\<rbrace> Env fmempty \<rho>\<^sub>3)"
    by (rule ftv_env_ext)
  then show ?thesis by (auto simp: ftv_single_env)
qed

text \<open>The quantified set of the call (1.2): with the result \<open>\<theta>\<close> of (1.1),
  \<open>\<rho>\<^sub>1\<theta> = {f : \<alpha>\<^sub>5 \<rightarrow> \<alpha>\<^sub>5}{x : \<gamma>\<^sub>2}\<rho>\<^sub>3\<close> and \<open>Ftv(\<rho>\<theta>) = {\<gamma>\<^sub>1, \<gamma>\<^sub>2, \<rho>\<^sub>3}\<close> for \<open>\<rho>\<theta> = {f : \<gamma>\<^sub>1}{x : \<gamma>\<^sub>2}\<rho>\<^sub>3\<close>.
  The tail \<open>\<rho>\<^sub>3\<close> is in the context, so only \<open>\<alpha>\<^sub>5\<close> is quantified (note H17).\<close>

lemma example_5_2_i_qvars:
  assumes "\<alpha>\<^sub>5 \<noteq> \<gamma>\<^sub>1" and "\<alpha>\<^sub>5 \<noteq> \<gamma>\<^sub>2"
  shows "clos_vars (\<lbrace>f : TVar \<alpha>\<^sub>5 \<rightarrow> TVar \<alpha>\<^sub>5\<rbrace> \<lbrace>x : TVar \<gamma>\<^sub>2\<rbrace> Env fmempty \<rho>\<^sub>3) {Inl \<gamma>\<^sub>1, Inl \<gamma>\<^sub>2, Inr \<rho>\<^sub>3} =
    {Inl \<alpha>\<^sub>5}"
proof (rule set_eqI)
  fix v
  let ?H = "\<lbrace>f : TVar \<alpha>\<^sub>5 \<rightarrow> TVar \<alpha>\<^sub>5\<rbrace> \<lbrace>x : TVar \<gamma>\<^sub>2\<rbrace> Env fmempty \<rho>\<^sub>3"
  let ?F = "{Inl \<gamma>\<^sub>1, Inl \<gamma>\<^sub>2, Inr \<rho>\<^sub>3}"
  show "v \<in> clos_vars ?H ?F \<longleftrightarrow> v \<in> {Inl \<alpha>\<^sub>5}"
  proof
    assume v: "v \<in> clos_vars ?H ?F"
    have "v \<in> ftv_env ?H" using v by (rule clos_vars_ftv)
    then have "v \<in> ftv (TVar \<alpha>\<^sub>5 \<rightarrow> TVar \<alpha>\<^sub>5) \<union> ftv (TVar \<gamma>\<^sub>2) \<union> {Inr \<rho>\<^sub>3}"
      by (simp only: ftv_example_5_2_i)
    moreover have "v \<notin> ?F" using v by (simp add: clos_vars_def)
    ultimately show "v \<in> {Inl \<alpha>\<^sub>5}" by auto
  next
    assume "v \<in> {Inl \<alpha>\<^sub>5}"
    then have v: "v = Inl \<alpha>\<^sub>5" by simp
    have "one_place ?H (Inl \<alpha>\<^sub>5)"
    proof (rule one_place_bindI[of _ f "TVar \<alpha>\<^sub>5 \<rightarrow> TVar \<alpha>\<^sub>5"])
      fix y B
      assume "elookup ?H y = Some B" and "y \<noteq> f"
      then have "B = TVar \<gamma>\<^sub>2" by (auto split: if_splits)
      then show "Inl \<alpha>\<^sub>5 \<notin> ftv B" using assms(2) by simp
    qed simp_all
    moreover have "Inl \<alpha>\<^sub>5 \<notin> ?F" using assms by simp
    ultimately show "v \<in> clos_vars ?H ?F" by (simp add: v clos_vars_def)
  qed
qed

text \<open>The typing of the whole term that the example derives from the result of (1).\<close>

lemma example_5_2_i_typing:
  assumes "\<alpha>\<^sub>5 \<noteq> \<gamma>\<^sub>1" and "\<alpha>\<^sub>5 \<noteq> \<gamma>\<^sub>2"
  shows "smono_env (\<lbrace>f : TVar \<gamma>\<^sub>1\<rbrace> \<lbrace>x : TVar \<gamma>\<^sub>2\<rbrace> Env fmempty \<rho>\<^sub>3) \<triangleright>
    Comp (App (Var f) (Var f)) (App (Lam f Id) (Lam x (Var x))) : TVar \<alpha>\<^sub>8 \<rightarrow> TVar \<alpha>\<^sub>8"
proof -
  let ?E = "\<lbrace>f : TVar \<gamma>\<^sub>1\<rbrace> \<lbrace>x : TVar \<gamma>\<^sub>2\<rbrace> Env fmempty \<rho>\<^sub>3"
  let ?H = "\<lbrace>f : TVar \<alpha>\<^sub>5 \<rightarrow> TVar \<alpha>\<^sub>5\<rbrace> \<lbrace>x : TVar \<gamma>\<^sub>2\<rbrace> Env fmempty \<rho>\<^sub>3"
  have F: "Ftv_env (smono_env ?E) = {Inl \<gamma>\<^sub>1, Inl \<gamma>\<^sub>2, Inr \<rho>\<^sub>3}"
    unfolding Ftv_env_smono ftv_example_5_2_i by auto
  have cl: "closure ?H (Ftv_env (smono_env ?E)) = sforall_set {|Inl \<alpha>\<^sub>5|} ?H"
    unfolding closure_sforall_set F example_5_2_i_qvars[OF assms] Abs_fset_singleton ..
  show ?thesis
  proof (rule sdtyping.Comp)
    show "smono_env ?E \<triangleright> App (Lam f Id) (Lam x (Var x)) : TEnv ?H" by (rule example_5_2_i_N)
    show "closure ?H (Ftv_env (smono_env ?E)) \<triangleright> App (Var f) (Var f) : TVar \<alpha>\<^sub>8 \<rightarrow> TVar \<alpha>\<^sub>8"
      unfolding cl by (rule example_5_2_i_ff)
  qed
qed

end

text \<open>The result of the example: infer terminates, and every run succeeds with a substitution
  that gives a typing of the term (Theorem 7).  In part 2, Theorem 9 applies to the whole term,
  so the result is also more general than the typing of \<open>example_5_2_i_typing\<close>, which is the
  instance \<open>\<tau>\<close> with \<open>\<rho>\<tau> = {f : \<gamma>\<^sub>1}{x : \<gamma>\<^sub>2}\<rho>\<^sub>3\<close> and \<open>\<alpha>\<tau> = \<alpha>\<^sub>8 \<rightarrow> \<alpha>\<^sub>8\<close> (type variables are numbers).\<close>

lemma example_5_2_i_infer:
  assumes fx: "f \<noteq> x" and p\<rho>: "pvar \<rho> = {||}" and V: "Inr \<rho> |\<in>| V" "Inl \<alpha> |\<in>| V"
  shows "\<exists>r. infer {||} (Env fmempty \<rho>) (Comp (App (Var f) (Var f)) (App (Lam f Id) (Lam x (Var x))))
      (TVar \<alpha>) V r"
    and "infer {||} (Env fmempty \<rho>) (Comp (App (Var f) (Var f)) (App (Lam f Id) (Lam x (Var x))))
      (TVar \<alpha>) V r \<Longrightarrow> \<exists>\<theta> V' \<mu>. r = Some (\<theta>, V') \<and>
      smono_env (snd \<theta> \<rho>) \<triangleright> Comp (App (Var f) (Var f)) (App (Lam f Id) (Lam x (Var x))) : fst \<theta> \<alpha> \<and>
      valid_subst \<mu> \<and> esubst \<mu> (snd \<theta> \<rho>) = \<lbrace>f : TVar 0\<rbrace> \<lbrace>x : TVar 1\<rbrace> Env fmempty (EVar {|f, x|} 0) \<and>
      tsubst \<mu> (fst \<theta> \<alpha>) = TVar 3 \<rightarrow> TVar 3"
proof -
  let ?E = "Env fmempty \<rho>"
  let ?M = "Comp (App (Var f) (Var f)) (App (Lam f Id) (Lam x (Var x)))"
  let ?\<rho>\<^sub>3 = "EVar {|f, x|} 0"
  let ?G = "\<lbrace>f : TVar 0\<rbrace> \<lbrace>x : TVar 1\<rbrace> Env fmempty ?\<rho>\<^sub>3"
  have inv: "infer_inv {||} ?E (TVar \<alpha>) V" using V by (simp add: infer_inv_def)
  show "\<exists>r. infer {||} ?E ?M (TVar \<alpha>) V r" using inv by (rule Theorem_6)
  let ?\<tau> = "((fst id_subst)(\<alpha> := TVar 3 \<rightarrow> TVar 3), (snd id_subst)(\<rho> := ?G))"
  have vG: "valid_env ?G" using fx by simp
  have va: "valid_subst ((fst id_subst)(\<alpha> := TVar 3 \<rightarrow> TVar 3), snd id_subst)"
    by (rule valid_subst_fst[where S = "{\<alpha>}", OF valid_id_subst]) simp_all
  have v\<tau>: "valid_subst ?\<tau>"
    using valid_subst_snd_upd[OF va vG] p\<rho> by simp
  have As\<tau>: "\<forall>v \<in> fset {||}. v \<notin> svar ?\<tau>" by simp
  have ty: "ssubst_env ?\<tau> (sforall_set {||} ?E) \<triangleright> ?M : tsubst ?\<tau> (TVar \<alpha>)"
  proof -
    have "smono_env ?G \<triangleright> ?M : TVar 3 \<rightarrow> TVar 3"
      by (rule example_5_2_i_typing[where \<gamma>\<^sub>1 = 0 and \<gamma>\<^sub>2 = 1 and \<alpha>\<^sub>5 = 2]) (use fx in simp_all)
    then show ?thesis by (simp only: ssubst_sforall_empty_var) (simp add: id_subst_def)
  qed
  show "\<exists>\<theta> V' \<mu>. r = Some (\<theta>, V') \<and> smono_env (snd \<theta> \<rho>) \<triangleright> ?M : fst \<theta> \<alpha> \<and> valid_subst \<mu> \<and>
      esubst \<mu> (snd \<theta> \<rho>) = ?G \<and> tsubst \<mu> (fst \<theta> \<alpha>) = TVar 3 \<rightarrow> TVar 3"
    if run: "infer {||} ?E ?M (TVar \<alpha>) V r"
  proof -
    obtain \<theta> V' where rS: "r = Some (\<theta>, V')" and t: "ssubst_env \<theta> (sforall_set {||} ?E) \<triangleright> ?M : tsubst \<theta> (TVar \<alpha>)"
      and pr: "\<forall>\<tau>'. valid_subst \<tau>' \<longrightarrow> (\<forall>v \<in> fset {||}. v \<notin> svar \<tau>') \<longrightarrow>
        ssubst_env \<tau>' (sforall_set {||} ?E) \<triangleright> ?M : tsubst \<tau>' (TVar \<alpha>) \<longrightarrow>
        (\<exists>\<mu>. valid_subst \<mu> \<and> (\<forall>v \<in> (ftv_env ?E - fset {||}) \<union> ftv (TVar \<alpha>). vimg \<tau>' v = tsubst \<mu> (vimg \<theta> v)))"
      using infer_principal[OF inv run v\<tau> As\<tau> ty] by blast
    have t': "smono_env (snd \<theta> \<rho>) \<triangleright> ?M : fst \<theta> \<alpha>" using t by (simp only: ssubst_sforall_empty_var tsubst_TVar')
    obtain \<mu> where v\<mu>: "valid_subst \<mu>"
      and m: "\<forall>v \<in> (ftv_env ?E - fset {||}) \<union> ftv (TVar \<alpha>). vimg ?\<tau> v = tsubst \<mu> (vimg \<theta> v)"
      using pr v\<tau> As\<tau> ty by blast
    have "vimg ?\<tau> (Inr \<rho>) = tsubst \<mu> (vimg \<theta> (Inr \<rho>))" using m by simp
    then have e1: "esubst \<mu> (snd \<theta> \<rho>) = ?G" by (simp add: id_subst_def)
    have "vimg ?\<tau> (Inl \<alpha>) = tsubst \<mu> (vimg \<theta> (Inl \<alpha>))" using m by simp
    then have e2: "tsubst \<mu> (fst \<theta> \<alpha>) = TVar 3 \<rightarrow> TVar 3" by (simp add: id_subst_def)
    show ?thesis using rS t' v\<mu> e1 e2 by blast
  qed
qed

subsection \<open>Example (ii) of Section 5.2\<close>

text \<open>Example (ii): the term \<open>(f f) \<circ> g\<close> has no typing in an environment monotype, as in part 1.
  The type \<open>H\<close> of \<open>g\<close> in the context \<open>G\<close> has no variable outside \<open>G\<close>, so the closure quantifies
  nothing; in part 2, the environment type variables of \<open>H\<close>, and in particular its tail, are
  in the context too (note H17).  So \<open>f f\<close> would be typed in the monomorphic context \<open>H\<close>, which is
  impossible.  So every run of infer on it fails (Theorem 7), and there is a run (Theorem 6).\<close>

lemma mono_self_app_untypable: "\<not> smono_env H \<triangleright> App (Var f) (Var f) : T"
proof
  assume "smono_env H \<triangleright> App (Var f) (Var f) : T"
  then obtain B where F1: "smono_env H \<triangleright> Var f : B \<rightarrow> T" and F2: "smono_env H \<triangleright> Var f : B"
    by (auto elim: sdtyping_AppE)
  have lk: "elookup H f = Some C" if C: "smono_env H \<triangleright> Var f : C" for C
    using C by (auto elim: sdtyping_VarE)
  from lk[OF F1] lk[OF F2] have "B \<rightarrow> T = B" by simp
  with fun_neq_self show False by blast
qed

lemma example_5_2_ii_untypable: "\<not> smono_env G \<triangleright> Comp (App (Var f) (Var f)) (Var g) : T"
proof
  assume "smono_env G \<triangleright> Comp (App (Var f) (Var f)) (Var g) : T"
  then obtain H where tg: "smono_env G \<triangleright> Var g : TEnv H"
    and tff: "closure H (Ftv_env (smono_env G)) \<triangleright> App (Var f) (Var f) : T"
    by (auto elim: sdtyping_CompE)
  from tg have "elookup G g = Some (TEnv H)" by (auto elim: sdtyping_VarE)
  then have fH: "ftv (TEnv H) \<subseteq> ftv_env G" by (rule ftv_elookup_subset)
  have cv: "clos_vars H (Ftv_env (smono_env G)) = {}"
  proof -
    have False if v: "v \<in> clos_vars H (Ftv_env (smono_env G))" for v
    proof -
      have "v \<in> ftv_env H" using v by (rule clos_vars_ftv)
      with fH have "v \<in> Ftv_env (smono_env G)" by auto
      with v show False by (simp add: clos_vars_def)
    qed
    then show ?thesis by blast
  qed
  have "smono_env H \<triangleright> App (Var f) (Var f) : T" using tff by (simp only: closure_empty[OF cv])
  with mono_self_app_untypable show False by blast
qed

lemma example_5_2_ii:
  assumes V: "Inr \<rho> |\<in>| V" "Inl \<alpha> |\<in>| V"
  shows "\<exists>r. infer {||} (Env fmempty \<rho>) (Comp (App (Var f) (Var f)) (Var g)) (TVar \<alpha>) V r"
    and "infer {||} (Env fmempty \<rho>) (Comp (App (Var f) (Var f)) (Var g)) (TVar \<alpha>) V r \<Longrightarrow> r = None"
proof -
  have inv: "infer_inv {||} (Env fmempty \<rho>) (TVar \<alpha>) V" using V by (simp add: infer_inv_def)
  show "\<exists>r. infer {||} (Env fmempty \<rho>) (Comp (App (Var f) (Var f)) (Var g)) (TVar \<alpha>) V r"
    using inv by (rule Theorem_6)
  show "r = None" if run: "infer {||} (Env fmempty \<rho>) (Comp (App (Var f) (Var f)) (Var g)) (TVar \<alpha>) V r"
  proof (cases r)
    case (Some p)
    obtain \<theta> V' where p: "p = (\<theta>, V')" by (cases p)
    have "ssubst_env \<theta> (sforall_set {||} (Env fmempty \<rho>)) \<triangleright> Comp (App (Var f) (Var f)) (Var g) :
        tsubst \<theta> (TVar \<alpha>)"
      using run[unfolded Some p] inv by (rule Theorem_7)
    then have "smono_env (snd \<theta> \<rho>) \<triangleright> Comp (App (Var f) (Var f)) (Var g) : fst \<theta> \<alpha>"
      by (simp only: ssubst_sforall_empty_var tsubst_TVar')
    with example_5_2_ii_untypable show ?thesis by blast
  qed simp
qed

subsection \<open>The closure and type substitutions (note H18)\<close>

text \<open>Without the renaming of its quantified variables, the closure does not commute with a type
  substitution up to the equivalence of \<open>\<le>\<close> (note H18): for \<open>H = {x : \<alpha>}\<rho>\<^sub>0\<close> with \<open>\<alpha>\<close>
  quantified and \<open>\<theta> = [\<alpha> := \<beta>]\<close> with \<open>\<beta> \<in> Ftv(\<epsilon>)\<close>, \<open>\<forall>(H, \<epsilon>)\<theta> = \<forall>\<alpha>.{x : \<alpha>}\<rho>\<^sub>0\<close> has the instance
  \<open>{x : \<gamma>}\<rho>\<^sub>0\<close> for \<open>\<gamma> \<noteq> \<beta>\<close>, which \<open>\<forall>(H\<theta>, \<epsilon>\<theta>) = {x : \<beta>}\<rho>\<^sub>0\<close> does not have.  After the renaming,
  they have the same instances (\<open>closure_ren_equiv\<close> of theory \<open>Syntax_Directed\<close>).\<close>

lemma closure_subst_needs_renaming:
  assumes xy: "x \<noteq> y" and p0: "pvar \<rho>\<^sub>0 = {|x, y|}" and \<alpha>\<beta>: "\<alpha> \<noteq> \<beta>" and \<gamma>\<beta>: "\<gamma> \<noteq> \<beta>"
  defines "H \<equiv> \<lbrace>x : TVar \<alpha>\<rbrace> Env fmempty \<rho>\<^sub>0" and "\<epsilon> \<equiv> smono_env (\<lbrace>y : TVar \<beta>\<rbrace> Env fmempty \<rho>\<^sub>0)"
    and "\<theta> \<equiv> tsingle \<alpha> (TVar \<beta>)"
  shows "\<lbrace>x : TVar \<gamma>\<rbrace> Env fmempty \<rho>\<^sub>0 \<in> sinsts_env (ssubst_env \<theta> (closure H (Ftv_env \<epsilon>)))"
    and "\<lbrace>x : TVar \<gamma>\<rbrace> Env fmempty \<rho>\<^sub>0 \<notin> sinsts_env (closure (esubst \<theta> H) (Ftv_env (ssubst_env \<theta> \<epsilon>)))"
    and "\<not> closure (esubst \<theta> H) (Ftv_env (ssubst_env \<theta> \<epsilon>)) \<preceq>\<^sub>e ssubst_env \<theta> (closure H (Ftv_env \<epsilon>))"
proof -
  have F: "Ftv_env \<epsilon> = {Inl \<beta>, Inr \<rho>\<^sub>0}" unfolding \<epsilon>_def Ftv_env_smono ftv_single_env by auto
  have cv: "clos_vars H (Ftv_env \<epsilon>) = {Inl \<alpha>}"
  proof (rule set_eqI)
    fix v
    show "v \<in> clos_vars H (Ftv_env \<epsilon>) \<longleftrightarrow> v \<in> {Inl \<alpha>}"
    proof
      assume v: "v \<in> clos_vars H (Ftv_env \<epsilon>)"
      then have "v \<in> ftv_env H" by (rule clos_vars_ftv)
      moreover have "v \<notin> Ftv_env \<epsilon>" using v by (simp add: clos_vars_def)
      moreover have "ftv_env H = {Inl \<alpha>, Inr \<rho>\<^sub>0}" unfolding H_def ftv_single_env by auto
      ultimately show "v \<in> {Inl \<alpha>}" by (auto simp: F)
    next
      assume "v \<in> {Inl \<alpha>}"
      then have v: "v = Inl \<alpha>" by simp
      have "one_place H (Inl \<alpha>)"
        by (rule one_place_bindI[of _ x "TVar \<alpha>"]) (auto simp: H_def split: if_splits)
      moreover have "Inl \<alpha> \<notin> Ftv_env \<epsilon>" using \<alpha>\<beta> by (simp add: F)
      ultimately show "v \<in> clos_vars H (Ftv_env \<epsilon>)" by (simp add: v clos_vars_def)
    qed
  qed
  have cl: "closure H (Ftv_env \<epsilon>) = sforall_set {|Inl \<alpha>|} H"
    unfolding closure_sforall_set cv Abs_fset_singleton ..
  have idle: "ssubst_env \<theta> (sforall_set {|Inl \<alpha>|} H) = sforall_set {|Inl \<alpha>|} H"
  proof (rule ssubst_env_idle)
    have "sdom \<theta> \<subseteq> {Inl \<alpha>}" unfolding \<theta>_def by (rule sdom_tsingle)
    moreover have "Inl \<alpha> \<notin> Ftv_env (sforall_set {|Inl \<alpha>|} H)" by (simp add: Ftv_sforall_set)
    ultimately show "sdom \<theta> \<inter> Ftv_env (sforall_set {|Inl \<alpha>|} H) = {}" by blast
  qed
  have i1: "\<lbrace>x : TVar \<gamma>\<rbrace> Env fmempty \<rho>\<^sub>0 \<in> sinsts_env (sforall_set {|Inl \<alpha>|} H)"
  proof -
    have e: "\<lbrace>x : TVar \<gamma>\<rbrace> Env fmempty \<rho>\<^sub>0 = sinst_env (tsingle \<alpha> (TVar \<gamma>)) (sforall_set {|Inl \<alpha>|} H)"
      by (simp add: sinst_env_sforall_set H_def srestrict_def fmmap_fmupd)
    have "valid_inst (tsingle \<alpha> (TVar \<gamma>))" by (rule valid_subst_inst) (simp add: valid_tsingle_iff)
    then show ?thesis unfolding sinsts_env_def e by blast
  qed
  show s1: "\<lbrace>x : TVar \<gamma>\<rbrace> Env fmempty \<rho>\<^sub>0 \<in> sinsts_env (ssubst_env \<theta> (closure H (Ftv_env \<epsilon>)))"
    using i1 by (simp only: cl idle)
  have eH: "esubst \<theta> H = \<lbrace>x : TVar \<beta>\<rbrace> Env fmempty \<rho>\<^sub>0" by (simp add: H_def \<theta>_def fmmap_fmupd)
  have e\<epsilon>: "ssubst_env \<theta> \<epsilon> = \<epsilon>"
  proof (rule ssubst_env_idle)
    have "sdom \<theta> \<subseteq> {Inl \<alpha>}" unfolding \<theta>_def by (rule sdom_tsingle)
    then show "sdom \<theta> \<inter> Ftv_env \<epsilon> = {}" using \<alpha>\<beta> F by auto
  qed
  have cv': "clos_vars (\<lbrace>x : TVar \<beta>\<rbrace> Env fmempty \<rho>\<^sub>0) (Ftv_env \<epsilon>) = {}"
  proof -
    have False if v: "v \<in> clos_vars (\<lbrace>x : TVar \<beta>\<rbrace> Env fmempty \<rho>\<^sub>0) (Ftv_env \<epsilon>)" for v
    proof -
      have "v \<in> ftv_env (\<lbrace>x : TVar \<beta>\<rbrace> Env fmempty \<rho>\<^sub>0)" using v by (rule clos_vars_ftv)
      then have "v \<in> {Inr \<rho>\<^sub>0, Inl \<beta>}" unfolding ftv_single_env by simp
      then have "v \<in> Ftv_env \<epsilon>" by (auto simp: F)
      with v show False by (simp add: clos_vars_def)
    qed
    then show ?thesis by blast
  qed
  have cl': "closure (esubst \<theta> H) (Ftv_env (ssubst_env \<theta> \<epsilon>)) = smono_env (\<lbrace>x : TVar \<beta>\<rbrace> Env fmempty \<rho>\<^sub>0)"
    unfolding eH e\<epsilon> by (rule closure_empty[OF cv'])
  show s2: "\<lbrace>x : TVar \<gamma>\<rbrace> Env fmempty \<rho>\<^sub>0 \<notin> sinsts_env (closure (esubst \<theta> H) (Ftv_env (ssubst_env \<theta> \<epsilon>)))"
  proof
    assume "\<lbrace>x : TVar \<gamma>\<rbrace> Env fmempty \<rho>\<^sub>0 \<in> sinsts_env (closure (esubst \<theta> H) (Ftv_env (ssubst_env \<theta> \<epsilon>)))"
    then have "\<lbrace>x : TVar \<gamma>\<rbrace> Env fmempty \<rho>\<^sub>0 = \<lbrace>x : TVar \<beta>\<rbrace> Env fmempty \<rho>\<^sub>0"
      by (simp only: cl' sinsts_env_smono singleton_iff)
    then have "elookup (\<lbrace>x : TVar \<gamma>\<rbrace> Env fmempty \<rho>\<^sub>0) x = elookup (\<lbrace>x : TVar \<beta>\<rbrace> Env fmempty \<rho>\<^sub>0) x"
      by (rule arg_cong)
    with \<gamma>\<beta> show False by simp
  qed
  show "\<not> closure (esubst \<theta> H) (Ftv_env (ssubst_env \<theta> \<epsilon>)) \<preceq>\<^sub>e ssubst_env \<theta> (closure H (Ftv_env \<epsilon>))"
    unfolding gen_inst_env_iff using s1 s2 by blast
qed


subsection \<open>The counterexample of note G39 and its variant (note H22)\<close>

text \<open>An environment monotype whose substitution instance has no bindings has no bindings, and
  its tail is mapped to an environment type variable.\<close>

lemma esubst_eq_empty:
  assumes e: "esubst \<mu> F = Env fmempty \<rho>"
  obtains \<rho>' where "F = Env fmempty \<rho>'" and "snd \<mu> \<rho>' = Env fmempty \<rho>"
proof -
  have n: "elookup (esubst \<mu> F) y = None" for y using e by simp
  have n1: "elookup (snd \<mu> (erow F)) y = None" for y
    using n[of y] by (auto simp: elookup_esubst elookup_None_iff split: if_splits)
  have n2: "elookup F y = None" for y
    using n[of y] n1[of y] by (auto simp: elookup_esubst elookup_None_iff split: if_splits)
  have r: "erow (snd \<mu> (erow F)) = \<rho>" using arg_cong[OF e, of erow] by simp
  have "F = Env fmempty (erow F)" by (rule env_eqI) (simp_all add: n2)
  moreover have "snd \<mu> (erow F) = Env fmempty \<rho>" by (rule env_eqI) (simp_all add: n1 r)
  ultimately show ?thesis by (rule that)
qed

text \<open>Under the quantified tail \<open>\<forall>\<rho>.\<rho>\<close>, a variable can have any type (rule Var\<open>\<triangleright>\<close> with an
  instance of the tail that binds it, as rule VarT of note H5), and \<open>id\<close> any environment type
  whose tail prohibits the variables of \<open>PVar(\<rho>)\<close>.\<close>

lemma sd_Var_quant_tail:
  assumes "w |\<in>| pvar \<rho>\<^sub>w" and "valid_ty T" and "pvar \<rho> = {||}"
  shows "SE fmempty (TBnd \<rho>) \<triangleright> Var w : T"
proof (rule sdtyping.Var[where \<phi> = "esingle \<rho> (\<lbrace>w : T\<rbrace> Env fmempty \<rho>\<^sub>w)"])
  show "valid_senv (SE fmempty (TBnd \<rho>))" by simp
  show "tail_only (SE fmempty (TBnd \<rho>))" by (simp add: tail_only_TBnd)
  show "valid_inst (esingle \<rho> (\<lbrace>w : T\<rbrace> Env fmempty \<rho>\<^sub>w))"
    by (rule valid_subst_inst) (simp add: valid_esingle_iff assms)
  show "elookup (sinst_env (esingle \<rho> (\<lbrace>w : T\<rbrace> Env fmempty \<rho>\<^sub>w)) (SE fmempty (TBnd \<rho>))) w = Some T"
    by simp
qed

lemma sd_Id_quant_tail:
  assumes "valid_env G" and "pvar \<rho> = {||}"
  shows "SE fmempty (TBnd \<rho>) \<triangleright> Id : TEnv G"
proof -
  have "SE fmempty (TBnd \<rho>) \<triangleright> Id : TEnv (sinst_env (esingle \<rho> G) (SE fmempty (TBnd \<rho>)))"
  proof (rule sdtyping.Id)
    show "valid_inst (esingle \<rho> G)" by (rule valid_subst_inst) (simp add: valid_esingle_iff assms)
  qed (simp_all add: tail_only_TBnd)
  moreover have "sinst_env (esingle \<rho> G) (SE fmempty (TBnd \<rho>)) = G" by (cases G) simp
  ultimately show ?thesis by simp
qed

text \<open>The closure of an environment type variable that is not in the context quantifies it.\<close>

lemma closure_empty_env:
  assumes "Inr \<rho> \<notin> F"
  shows "closure (Env fmempty \<rho>) F = SE fmempty (TBnd \<rho>)"
proof -
  have "one_place (Env fmempty \<rho>) (Inr \<rho>)" by (simp add: one_place_def)
  then have "Inr \<rho> \<in> clos_vars (Env fmempty \<rho>) F" using assms by (simp add: clos_vars_def)
  then show ?thesis by (simp add: closure_SE)
qed

context
  fixes x :: var and \<alpha> :: tvar and \<rho>\<^sub>0 :: evar
  assumes px: "x |\<in>| pvar \<rho>\<^sub>0"
begin

text \<open>In the context \<open>\<forall>\<alpha>.{x : \<alpha>}\<rho>\<^sub>0\<close>, \<open>x\<close> has every type.\<close>

lemma G39_x_typing:
  assumes vT: "valid_ty T"
  shows "sforall_set {|Inl \<alpha>|} (\<lbrace>x : TVar \<alpha>\<rbrace> Env fmempty \<rho>\<^sub>0) \<triangleright> Var x : T"
proof (rule sdtyping.Var[where \<phi> = "tsingle \<alpha> T"])
  show "valid_senv (sforall_set {|Inl \<alpha>|} (\<lbrace>x : TVar \<alpha>\<rbrace> Env fmempty \<rho>\<^sub>0))" using px by simp
  show "tail_only (sforall_set {|Inl \<alpha>|} (\<lbrace>x : TVar \<alpha>\<rbrace> Env fmempty \<rho>\<^sub>0))"
    by (simp add: tail_only_sforall_set)
  show "valid_inst (tsingle \<alpha> T)" by (rule valid_subst_inst) (simp add: valid_tsingle_iff vT)
  show "elookup (sinst_env (tsingle \<alpha> T) (sforall_set {|Inl \<alpha>|} (\<lbrace>x : TVar \<alpha>\<rbrace> Env fmempty \<rho>\<^sub>0))) x = Some T"
    by (simp add: sinst_env_sforall_set elookup_esubst srestrict_def)
qed

lemma G39_Ftv: "Ftv_env (sforall_set {|Inl \<alpha>|} (\<lbrace>x : TVar \<alpha>\<rbrace> Env fmempty \<rho>\<^sub>0)) = {Inr \<rho>\<^sub>0}"
  unfolding Ftv_sforall_set ftv_single_env by auto

text \<open>A term \<open>M\<close> typed under \<open>\<forall>\<rho>\<^sub>1.\<rho>\<^sub>1\<close> (with \<open>PVar(\<rho>\<^sub>1) = \<emptyset>\<close>) gives a typing of \<open>M \<circ> x\<close>: \<open>x\<close> gets the
  type \<open>\<rho>\<^sub>1\<close>, which is not in the context, and the closure quantifies it.\<close>

lemma G39_comp:
  assumes tM: "SE fmempty (TBnd (EVar {||} 0)) \<triangleright> M : T"
  shows "sforall_set {|Inl \<alpha>|} (\<lbrace>x : TVar \<alpha>\<rbrace> Env fmempty \<rho>\<^sub>0) \<triangleright> Comp M (Var x) : T"
proof -
  let ?\<epsilon> = "sforall_set {|Inl \<alpha>|} (\<lbrace>x : TVar \<alpha>\<rbrace> Env fmempty \<rho>\<^sub>0)"
  have n: "Inr (EVar {||} 0) \<notin> Ftv_env ?\<epsilon>" unfolding G39_Ftv using px by auto
  have tx: "?\<epsilon> \<triangleright> Var x : TEnv (Env fmempty (EVar {||} 0))" by (rule G39_x_typing) simp
  have tM': "closure (Env fmempty (EVar {||} 0)) (Ftv_env ?\<epsilon>) \<triangleright> M : T"
    unfolding closure_empty_env[OF n] by (rule tM)
  show ?thesis using tx tM' by (rule sdtyping.Comp)
qed

text \<open>The term \<open>(w w) \<circ> x\<close> of note G39, with the expected type \<open>\<delta> \<rightarrow> \<delta>\<close>.  It is typable in part 1
  too (\<open>G39_typing\<close> of part 1, whose closure quantifies a general type variable of the type of
  \<open>x\<close>), but there every run of infer on it fails (\<open>Theorem_9_fails\<close> of part 1).  In part 2 it also
  has the typing below, in which \<open>x\<close> gets the type \<open>\<rho>\<^sub>1\<close>: the closure quantifies the tail \<open>\<rho>\<^sub>1\<close>, and
  the two uses of \<open>w\<close> instantiate it separately.  By Theorem 9, every run of infer succeeds, and
  the result is principal.\<close>

theorem G39_typing:
  "sforall_set {|Inl \<alpha>|} (\<lbrace>x : TVar \<alpha>\<rbrace> Env fmempty \<rho>\<^sub>0) \<triangleright> Comp (App (Var w) (Var w)) (Var x) :
     TVar \<delta> \<rightarrow> TVar \<delta>"
proof (rule G39_comp)
  have w1: "SE fmempty (TBnd (EVar {||} 0)) \<triangleright> Var w : (TVar \<delta> \<rightarrow> TVar \<delta>) \<rightarrow> (TVar \<delta> \<rightarrow> TVar \<delta>)"
    by (rule sd_Var_quant_tail[of w "EVar {|w|} 0"]) simp_all
  have w2: "SE fmempty (TBnd (EVar {||} 0)) \<triangleright> Var w : TVar \<delta> \<rightarrow> TVar \<delta>"
    by (rule sd_Var_quant_tail[of w "EVar {|w|} 0"]) simp_all
  show "SE fmempty (TBnd (EVar {||} 0)) \<triangleright> App (Var w) (Var w) : TVar \<delta> \<rightarrow> TVar \<delta>"
    using w1 w2 by (rule sdtyping.App)
qed

theorem Theorem_9_G39:
  assumes inv: "infer_inv {|Inl \<alpha>|} (\<lbrace>x : TVar \<alpha>\<rbrace> Env fmempty \<rho>\<^sub>0) (TVar \<delta> \<rightarrow> TVar \<delta>) V"
  shows "\<exists>r. infer {|Inl \<alpha>|} (\<lbrace>x : TVar \<alpha>\<rbrace> Env fmempty \<rho>\<^sub>0) (Comp (App (Var w) (Var w)) (Var x))
      (TVar \<delta> \<rightarrow> TVar \<delta>) V r"
    and "infer {|Inl \<alpha>|} (\<lbrace>x : TVar \<alpha>\<rbrace> Env fmempty \<rho>\<^sub>0) (Comp (App (Var w) (Var w)) (Var x))
      (TVar \<delta> \<rightarrow> TVar \<delta>) V r \<Longrightarrow> \<exists>\<theta> V' \<mu>. r = Some (\<theta>, V') \<and> valid_subst \<mu> \<and>
      (\<forall>v \<in> (ftv_env (\<lbrace>x : TVar \<alpha>\<rbrace> Env fmempty \<rho>\<^sub>0) - fset {|Inl \<alpha>|}) \<union> ftv (TVar \<delta> \<rightarrow> TVar \<delta>).
        tsubst \<mu> (vimg \<theta> v) = var_ty v)"
proof -
  show "\<exists>r. infer {|Inl \<alpha>|} (\<lbrace>x : TVar \<alpha>\<rbrace> Env fmempty \<rho>\<^sub>0) (Comp (App (Var w) (Var w)) (Var x))
      (TVar \<delta> \<rightarrow> TVar \<delta>) V r"
    using inv by (rule Theorem_6)
  show "\<exists>\<theta> V' \<mu>. r = Some (\<theta>, V') \<and> valid_subst \<mu> \<and>
      (\<forall>v \<in> (ftv_env (\<lbrace>x : TVar \<alpha>\<rbrace> Env fmempty \<rho>\<^sub>0) - fset {|Inl \<alpha>|}) \<union> ftv (TVar \<delta> \<rightarrow> TVar \<delta>).
        tsubst \<mu> (vimg \<theta> v) = var_ty v)"
    if run: "infer {|Inl \<alpha>|} (\<lbrace>x : TVar \<alpha>\<rbrace> Env fmempty \<rho>\<^sub>0) (Comp (App (Var w) (Var w)) (Var x))
      (TVar \<delta> \<rightarrow> TVar \<delta>) V r"
    using inv G39_typing run by (rule Theorem_9_id(2))
qed

text \<open>The quantified set of the case \<open>M \<circ> N\<close> (note H22): in every run on \<open>M \<circ> x\<close> in this
  context, for any \<open>M\<close> (so for \<open>(w w) \<circ> x\<close> and for its variant below), the first call succeeds and
  gives \<open>x\<close> the type \<open>\<rho>\<^sub>1\<theta>\<^sub>1 = \<rho>'\<close>, an environment type variable without bindings, which is not
  in \<open>(\<forall>\<alpha>.E)\<theta>\<^sub>1\<close>; so the quantified set of the second call contains it.  The proof uses the
  principality of the first call (Theorem 9 for the identity).\<close>

lemma G39_first_call:
  assumes inv: "infer_inv {|Inl \<alpha>|} (\<lbrace>x : TVar \<alpha>\<rbrace> Env fmempty \<rho>\<^sub>0) B V"
    and run: "infer {|Inl \<alpha>|} (\<lbrace>x : TVar \<alpha>\<rbrace> Env fmempty \<rho>\<^sub>0) (Comp M (Var x)) B V r"
  obtains \<rho>\<^sub>1 \<theta>\<^sub>1 V\<^sub>1 \<rho>' where "Inr \<rho>\<^sub>1 |\<notin>| V" and "pvar \<rho>\<^sub>1 = {||}"
    and "infer {|Inl \<alpha>|} (\<lbrace>x : TVar \<alpha>\<rbrace> Env fmempty \<rho>\<^sub>0) (Var x) (TEnv (Env fmempty \<rho>\<^sub>1))
      (finsert (Inr \<rho>\<^sub>1) V) (Some (\<theta>\<^sub>1, V\<^sub>1))"
    and "snd \<theta>\<^sub>1 \<rho>\<^sub>1 = Env fmempty \<rho>'"
    and "Inr \<rho>' |\<in>| comp_qvars {|Inl \<alpha>|} (\<lbrace>x : TVar \<alpha>\<rbrace> Env fmempty \<rho>\<^sub>0) \<theta>\<^sub>1 \<rho>\<^sub>1"
    and "\<exists>r2. infer (comp_qvars {|Inl \<alpha>|} (\<lbrace>x : TVar \<alpha>\<rbrace> Env fmempty \<rho>\<^sub>0) \<theta>\<^sub>1 \<rho>\<^sub>1) (Env fmempty \<rho>') M
       (tsubst \<theta>\<^sub>1 B) V\<^sub>1 r2 \<and> r = map_option (\<lambda>(\<theta>\<^sub>2, V\<^sub>2). (\<theta>\<^sub>1 \<circ>\<^sub>s \<theta>\<^sub>2, V\<^sub>2)) r2"
proof -
  let ?E = "\<lbrace>x : TVar \<alpha>\<rbrace> Env fmempty \<rho>\<^sub>0"
  let ?As = "{|Inl \<alpha>|}"
  obtain \<rho>\<^sub>1 r1 where \<rho>1: "Inr \<rho>\<^sub>1 |\<notin>| V" and p\<rho>1: "pvar \<rho>\<^sub>1 = {||}"
    and r1: "infer ?As ?E (Var x) (TEnv (Env fmempty \<rho>\<^sub>1)) (finsert (Inr \<rho>\<^sub>1) V) r1"
    and "r1 = None \<longrightarrow> r = None"
    and cont: "\<forall>\<theta>\<^sub>1 V\<^sub>1. r1 = Some (\<theta>\<^sub>1, V\<^sub>1) \<longrightarrow> (\<exists>r2. infer (comp_qvars ?As ?E \<theta>\<^sub>1 \<rho>\<^sub>1) (snd \<theta>\<^sub>1 \<rho>\<^sub>1) M
       (tsubst \<theta>\<^sub>1 B) V\<^sub>1 r2 \<and> r = map_option (\<lambda>(\<theta>\<^sub>2, V\<^sub>2). (\<theta>\<^sub>1 \<circ>\<^sub>s \<theta>\<^sub>2, V\<^sub>2)) r2)"
    using run by (rule infer_CompE_gen)
  have inv1: "infer_inv ?As ?E (TEnv (Env fmempty \<rho>\<^sub>1)) (finsert (Inr \<rho>\<^sub>1) V)"
    using inv \<rho>1 p\<rho>1 by (rule Comp_inv(1))
  have ty1: "sforall_set ?As (esubst id_subst ?E) \<triangleright> Var x : tsubst id_subst (TEnv (Env fmempty \<rho>\<^sub>1))"
    unfolding esubst_id tsubst_id by (rule G39_x_typing) simp
  have As_id: "\<forall>v \<in> fset ?As. v \<notin> svar id_subst" by (simp add: svar_def sdom_def id_subst_def)
  obtain \<theta>\<^sub>1 V\<^sub>1 \<mu> where r1S: "r1 = Some (\<theta>\<^sub>1, V\<^sub>1)" and v\<mu>: "valid_subst \<mu>"
    and m: "\<forall>v \<in> (ftv_env ?E - fset ?As) \<union> ftv (TEnv (Env fmempty \<rho>\<^sub>1)).
      vimg id_subst v = tsubst \<mu> (vimg \<theta>\<^sub>1 v)"
    by (rule complete_forD[OF complete_all inv1 valid_id_subst As_id ty1 r1])
  have res1: "infer_res ?As ?E (TEnv (Env fmempty \<rho>\<^sub>1)) (finsert (Inr \<rho>\<^sub>1) V) \<theta>\<^sub>1 V\<^sub>1"
    using r1[unfolded r1S] inv1 refl by (rule infer_res_Some)
  have As1: "\<forall>v \<in> fset ?As. v \<notin> svar \<theta>\<^sub>1" using res1 inv1 by (rule infer_res_As)
  have "Inr \<rho>\<^sub>1 \<in> (ftv_env ?E - fset ?As) \<union> ftv (TEnv (Env fmempty \<rho>\<^sub>1))" by simp
  then have "vimg id_subst (Inr \<rho>\<^sub>1) = tsubst \<mu> (vimg \<theta>\<^sub>1 (Inr \<rho>\<^sub>1))" using m by blast
  then have e1: "esubst \<mu> (snd \<theta>\<^sub>1 \<rho>\<^sub>1) = Env fmempty \<rho>\<^sub>1" by (simp add: id_subst_def)
  have "Inr \<rho>\<^sub>0 \<in> (ftv_env ?E - fset ?As) \<union> ftv (TEnv (Env fmempty \<rho>\<^sub>1))" unfolding ftv_single_env by simp
  then have "vimg id_subst (Inr \<rho>\<^sub>0) = tsubst \<mu> (vimg \<theta>\<^sub>1 (Inr \<rho>\<^sub>0))" using m by blast
  then have e0: "esubst \<mu> (snd \<theta>\<^sub>1 \<rho>\<^sub>0) = Env fmempty \<rho>\<^sub>0" by (simp add: id_subst_def)
  obtain \<rho>' where s1: "snd \<theta>\<^sub>1 \<rho>\<^sub>1 = Env fmempty \<rho>'" and m1: "snd \<mu> \<rho>' = Env fmempty \<rho>\<^sub>1"
    using e1 by (rule esubst_eq_empty)
  obtain \<rho>'' where s0: "snd \<theta>\<^sub>1 \<rho>\<^sub>0 = Env fmempty \<rho>''" and m0: "snd \<mu> \<rho>'' = Env fmempty \<rho>\<^sub>0"
    using e0 by (rule esubst_eq_empty)
  have "Inr \<rho>\<^sub>0 \<in> ftv_env ?E" unfolding ftv_single_env by simp
  moreover have "ftv_env ?E \<subseteq> fset V" using inv by (simp add: infer_inv_def)
  ultimately have "Inr \<rho>\<^sub>0 \<in> fset V" by blast
  with \<rho>1 have \<rho>01: "\<rho>\<^sub>1 \<noteq> \<rho>\<^sub>0" by auto
  have ne: "\<rho>' \<noteq> \<rho>''" using m1 m0 \<rho>01 by auto
  have \<alpha>1: "fst \<theta>\<^sub>1 \<alpha> = TVar \<alpha>"
  proof -
    have "Inl \<alpha> \<notin> sdom \<theta>\<^sub>1" using As1 sdom_subset_svar[of \<theta>\<^sub>1] by auto
    then show ?thesis by (simp add: in_sdom_iff)
  qed
  have eE: "esubst \<theta>\<^sub>1 ?E = \<lbrace>x : TVar \<alpha>\<rbrace> Env fmempty \<rho>''" by (simp add: s0 \<alpha>1 fmmap_fmupd)
  have F1: "ftv_env (esubst \<theta>\<^sub>1 ?E) - fset ?As = {Inr \<rho>''}" unfolding eE ftv_single_env by auto
  have "Inr \<rho>' \<in> clos_vars (snd \<theta>\<^sub>1 \<rho>\<^sub>1) (ftv_env (esubst \<theta>\<^sub>1 ?E) - fset ?As)"
    unfolding s1 F1 clos_vars_def one_place_def using ne by simp
  then have q: "Inr \<rho>' |\<in>| comp_qvars ?As ?E \<theta>\<^sub>1 \<rho>\<^sub>1" by (simp add: fset_comp_qvars)
  from cont r1S have "\<exists>r2. infer (comp_qvars ?As ?E \<theta>\<^sub>1 \<rho>\<^sub>1) (snd \<theta>\<^sub>1 \<rho>\<^sub>1) M (tsubst \<theta>\<^sub>1 B) V\<^sub>1 r2 \<and>
      r = map_option (\<lambda>(\<theta>\<^sub>2, V\<^sub>2). (\<theta>\<^sub>1 \<circ>\<^sub>s \<theta>\<^sub>2, V\<^sub>2)) r2"
    by blast
  then have c2: "\<exists>r2. infer (comp_qvars ?As ?E \<theta>\<^sub>1 \<rho>\<^sub>1) (Env fmempty \<rho>') M (tsubst \<theta>\<^sub>1 B) V\<^sub>1 r2 \<and>
      r = map_option (\<lambda>(\<theta>\<^sub>2, V\<^sub>2). (\<theta>\<^sub>1 \<circ>\<^sub>s \<theta>\<^sub>2, V\<^sub>2)) r2"
    by (simp only: s1)
  show ?thesis using \<rho>1 p\<rho>1 r1[unfolded r1S] s1 q c2 by (rule that)
qed

text \<open>The variant \<open>((id/a)\<cdot>id) \<circ> x\<close> (section 3.2 of \<^verbatim>\<open>PRINCIPAL_TYPING.md\<close>), with the expected
  type \<open>\<delta>\<close>.  In part 1 it has no principal typing.  In part 2 the two uses of \<open>id\<close> instantiate the
  quantified tail \<open>\<rho>\<^sub>1\<close> separately, and the principal result maps \<open>\<delta>\<close> to \<open>{a : \<rho>'}\<rho>''\<close> with two
  distinct environment type variables that are not in the context (note H22).\<close>

lemma G39_variant_typing:
  assumes pb: "a |\<in>| pvar \<rho>\<^sub>b"
  shows "sforall_set {|Inl \<alpha>|} (\<lbrace>x : TVar \<alpha>\<rbrace> Env fmempty \<rho>\<^sub>0) \<triangleright> Comp (Extn Id a Id) (Var x) :
    TEnv (\<lbrace>a : TEnv (Env fmempty \<rho>\<^sub>a)\<rbrace> Env fmempty \<rho>\<^sub>b)"
proof (rule G39_comp)
  have t1: "SE fmempty (TBnd (EVar {||} 0)) \<triangleright> Id : TEnv (Env fmempty \<rho>\<^sub>a)"
    by (rule sd_Id_quant_tail) simp_all
  have t2: "SE fmempty (TBnd (EVar {||} 0)) \<triangleright> Id : TEnv (\<lbrace>a : TVar 0\<rbrace> Env fmempty \<rho>\<^sub>b)"
    by (rule sd_Id_quant_tail) (use pb in simp_all)
  show "SE fmempty (TBnd (EVar {||} 0)) \<triangleright> Extn Id a Id : TEnv (\<lbrace>a : TEnv (Env fmempty \<rho>\<^sub>a)\<rbrace> Env fmempty \<rho>\<^sub>b)"
    using t1 t2 by (rule sdtyping.Extn) simp
qed

theorem Theorem_9_G39_variant:
  assumes inv: "infer_inv {|Inl \<alpha>|} (\<lbrace>x : TVar \<alpha>\<rbrace> Env fmempty \<rho>\<^sub>0) (TVar \<delta>) V"
  shows "\<exists>r. infer {|Inl \<alpha>|} (\<lbrace>x : TVar \<alpha>\<rbrace> Env fmempty \<rho>\<^sub>0) (Comp (Extn Id a Id) (Var x)) (TVar \<delta>) V r"
    and "infer {|Inl \<alpha>|} (\<lbrace>x : TVar \<alpha>\<rbrace> Env fmempty \<rho>\<^sub>0) (Comp (Extn Id a Id) (Var x)) (TVar \<delta>) V r \<Longrightarrow>
      \<exists>\<theta> V' \<rho>' \<rho>''. r = Some (\<theta>, V') \<and> fst \<theta> \<delta> = TEnv (\<lbrace>a : TEnv (Env fmempty \<rho>')\<rbrace> Env fmempty \<rho>'') \<and>
        \<rho>' \<noteq> \<rho>'' \<and>
        Inr \<rho>' \<notin> Ftv_env (ssubst_env \<theta> (sforall_set {|Inl \<alpha>|} (\<lbrace>x : TVar \<alpha>\<rbrace> Env fmempty \<rho>\<^sub>0))) \<and>
        Inr \<rho>'' \<notin> Ftv_env (ssubst_env \<theta> (sforall_set {|Inl \<alpha>|} (\<lbrace>x : TVar \<alpha>\<rbrace> Env fmempty \<rho>\<^sub>0)))"
proof -
  let ?E = "\<lbrace>x : TVar \<alpha>\<rbrace> Env fmempty \<rho>\<^sub>0" and ?As = "{|Inl \<alpha>|}"
  let ?M = "Comp (Extn Id a Id) (Var x)"
  show "\<exists>r. infer ?As ?E ?M (TVar \<delta>) V r" using inv by (rule Theorem_6)
  show "\<exists>\<theta> V' \<rho>' \<rho>''. r = Some (\<theta>, V') \<and> fst \<theta> \<delta> = TEnv (\<lbrace>a : TEnv (Env fmempty \<rho>')\<rbrace> Env fmempty \<rho>'') \<and>
      \<rho>' \<noteq> \<rho>'' \<and> Inr \<rho>' \<notin> Ftv_env (ssubst_env \<theta> (sforall_set ?As ?E)) \<and>
      Inr \<rho>'' \<notin> Ftv_env (ssubst_env \<theta> (sforall_set ?As ?E))"
    if run: "infer ?As ?E ?M (TVar \<delta>) V r"
  proof -
    obtain X0 n0 where r0: "\<rho>\<^sub>0 = EVar X0 n0" by (cases \<rho>\<^sub>0)
    let ?\<rho>a = "EVar {||} 0" and ?\<rho>b = "EVar {|a|} (Suc n0)"
    let ?T = "TEnv (\<lbrace>a : TEnv (Env fmempty ?\<rho>a)\<rbrace> Env fmempty ?\<rho>b)"
    let ?\<tau> = "tsingle \<delta> ?T"
    have \<alpha>\<delta>: "\<alpha> \<noteq> \<delta>" using inv by (auto simp: infer_inv_def)
    have v\<tau>: "valid_subst ?\<tau>" by (simp add: valid_tsingle_iff)
    have fT: "ftv ?T = {Inr ?\<rho>a, Inr ?\<rho>b}" by (simp only: ftv.simps ftv_single_env) auto
    have s\<tau>: "svar ?\<tau> \<subseteq> {Inl \<delta>} \<union> ftv ?T"
    proof
      fix v
      assume "v \<in> svar ?\<tau>"
      then obtain u where u: "u \<in> sdom ?\<tau>" and vu: "v = u \<or> v \<in> ftv (vimg ?\<tau> u)" by (auto simp: svar_def)
      have "u = Inl \<delta>" using u sdom_tsingle[of \<delta> ?T] by auto
      with vu show "v \<in> {Inl \<delta>} \<union> ftv ?T" by auto
    qed
    have As\<tau>: "\<forall>v \<in> fset ?As. v \<notin> svar ?\<tau>" using s\<tau> fT \<alpha>\<delta> by auto
    have idle: "ssubst_env ?\<tau> (sforall_set ?As ?E) = sforall_set ?As ?E"
    proof (rule ssubst_env_idle)
      show "sdom ?\<tau> \<inter> Ftv_env (sforall_set ?As ?E) = {}" using sdom_tsingle[of \<delta> ?T] G39_Ftv by auto
    qed
    have ty: "ssubst_env ?\<tau> (sforall_set ?As ?E) \<triangleright> ?M : tsubst ?\<tau> (TVar \<delta>)"
      unfolding idle using G39_variant_typing[of a ?\<rho>b ?\<rho>a] by simp
    obtain \<theta> V' where rS: "r = Some (\<theta>, V')"
      and t: "ssubst_env \<theta> (sforall_set ?As ?E) \<triangleright> ?M : tsubst \<theta> (TVar \<delta>)"
      and pr: "\<forall>\<tau>'. valid_subst \<tau>' \<longrightarrow> (\<forall>v \<in> fset ?As. v \<notin> svar \<tau>') \<longrightarrow>
        ssubst_env \<tau>' (sforall_set ?As ?E) \<triangleright> ?M : tsubst \<tau>' (TVar \<delta>) \<longrightarrow>
        (\<exists>\<mu>. valid_subst \<mu> \<and> (\<forall>v \<in> (ftv_env ?E - fset ?As) \<union> ftv (TVar \<delta>). vimg \<tau>' v = tsubst \<mu> (vimg \<theta> v)))"
      using infer_principal[OF inv run v\<tau> As\<tau> ty] by blast
    obtain \<mu> where v\<mu>: "valid_subst \<mu>"
      and m: "\<forall>v \<in> (ftv_env ?E - fset ?As) \<union> ftv (TVar \<delta>). vimg ?\<tau> v = tsubst \<mu> (vimg \<theta> v)"
      using pr v\<tau> As\<tau> ty by blast
    have res: "infer_res ?As ?E (TVar \<delta>) V \<theta> V'" using run[unfolded rS] inv refl by (rule infer_res_Some)
    have v\<theta>: "valid_subst \<theta>" using res by (simp add: infer_res_def res_on_def)
    have As\<theta>: "\<forall>v \<in> fset ?As. v \<notin> svar \<theta>" using res inv by (rule infer_res_As)
    let ?F = "Ftv_env (ssubst_env \<theta> (sforall_set ?As ?E))"
    from t obtain H where tE: "closure H ?F \<triangleright> Extn Id a Id : fst \<theta> \<delta>"
      by (auto elim: sdtyping_CompE)
    from tE obtain A' H' where e\<delta>: "fst \<theta> \<delta> = TEnv (\<lbrace>a : A'\<rbrace> H')" and tI: "closure H ?F \<triangleright> Id : A'"
      and aH': "a |\<notin>| edom H'"
      by (auto elim: sdtyping_ExtnE)
    from tI obtain \<phi> where eA: "A' = TEnv (sinst_env \<phi> (closure H ?F))" by (auto elim: sdtyping_IdE)
    define EA where "EA = sinst_env \<phi> (closure H ?F)"
    have eA': "A' = TEnv EA" using eA by (simp add: EA_def)
    have "valid_ty (fst \<theta> \<delta>)" using v\<theta> by (rule valid_substD(1))
    then have "valid_env (\<lbrace>a : A'\<rbrace> H')" using e\<delta> by simp
    then have pa: "a |\<in>| pvar (erow H')" using aH' by (simp add: valid_env_ext)
    have na: "a |\<notin>| edom (snd \<mu> (erow H'))" using valid_substD(3)[OF v\<mu>, of "erow H'"] pa by auto
    have "Inl \<delta> \<in> (ftv_env ?E - fset ?As) \<union> ftv (TVar \<delta>)" by simp
    then have "vimg ?\<tau> (Inl \<delta>) = tsubst \<mu> (vimg \<theta> (Inl \<delta>))" using m by blast
    then have e\<mu>: "esubst \<mu> (\<lbrace>a : TEnv EA\<rbrace> H') = \<lbrace>a : TEnv (Env fmempty ?\<rho>a)\<rbrace> Env fmempty ?\<rho>b"
      using e\<delta> eA' by simp
    have "elookup (esubst \<mu> (\<lbrace>a : TEnv EA\<rbrace> H')) a = Some (TEnv (esubst \<mu> EA))"
      using na by (simp add: elookup_esubst)
    then have "esubst \<mu> EA = Env fmempty ?\<rho>a" using e\<mu> by simp
    then obtain \<rho>A where EA: "EA = Env fmempty \<rho>A" and mA: "snd \<mu> \<rho>A = Env fmempty ?\<rho>a"
      by (rule esubst_eq_empty)
    have eH': "esubst \<mu> H' = Env fmempty ?\<rho>b"
    proof (rule env_eqI)
      have "erow (esubst \<mu> (\<lbrace>a : TEnv EA\<rbrace> H')) = ?\<rho>b" using e\<mu> by simp
      then show "erow (esubst \<mu> H') = erow (Env fmempty ?\<rho>b)" by simp
    next
      fix y
      show "elookup (esubst \<mu> H') y = elookup (Env fmempty ?\<rho>b) y"
      proof (cases "y = a")
        case True
        then show ?thesis using na aH' by (simp add: elookup_esubst elookup_None_iff)
      next
        case False
        have "elookup (esubst \<mu> (\<lbrace>a : TEnv EA\<rbrace> H')) y = elookup (esubst \<mu> H') y"
          using False by (simp add: elookup_esubst)
        then show ?thesis using e\<mu> False by simp
      qed
    qed
    then obtain \<rho>B where H': "H' = Env fmempty \<rho>B" and mB: "snd \<mu> \<rho>B = Env fmempty ?\<rho>b"
      by (rule esubst_eq_empty)
    have "Inr \<rho>\<^sub>0 \<in> (ftv_env ?E - fset ?As) \<union> ftv (TVar \<delta>)" unfolding ftv_single_env by simp
    then have "vimg ?\<tau> (Inr \<rho>\<^sub>0) = tsubst \<mu> (vimg \<theta> (Inr \<rho>\<^sub>0))" using m by blast
    then have "esubst \<mu> (snd \<theta> \<rho>\<^sub>0) = Env fmempty \<rho>\<^sub>0" by simp
    then obtain \<rho>C where s0: "snd \<theta> \<rho>\<^sub>0 = Env fmempty \<rho>C" and mC: "snd \<mu> \<rho>C = Env fmempty \<rho>\<^sub>0"
      by (rule esubst_eq_empty)
    have \<alpha>1: "fst \<theta> \<alpha> = TVar \<alpha>"
    proof -
      have "Inl \<alpha> \<notin> sdom \<theta>" using As\<theta> sdom_subset_svar[of \<theta>] by auto
      then show ?thesis by (simp add: in_sdom_iff)
    qed
    have eE: "esubst \<theta> ?E = \<lbrace>x : TVar \<alpha>\<rbrace> Env fmempty \<rho>C" by (simp add: s0 \<alpha>1 fmmap_fmupd)
    have F: "?F = {Inr \<rho>C}"
    proof -
      have "?F = ftv_env (esubst \<theta> ?E) - fset ?As"
        by (simp only: ssubst_sforall_set[OF As\<theta>] Ftv_sforall_set)
      also have "\<dots> = {Inr \<rho>C}" unfolding eE ftv_single_env by auto
      finally show ?thesis .
    qed
    have a0: "?\<rho>a \<noteq> \<rho>\<^sub>0" using px by auto
    have b0: "?\<rho>b \<noteq> \<rho>\<^sub>0" using r0 by simp
    have AB: "\<rho>A \<noteq> \<rho>B" using mA mB by auto
    have AC: "\<rho>A \<noteq> \<rho>C" using mA mC a0 by auto
    have BC: "\<rho>B \<noteq> \<rho>C" using mB mC b0 by auto
    have "fst \<theta> \<delta> = TEnv (\<lbrace>a : TEnv (Env fmempty \<rho>A)\<rbrace> Env fmempty \<rho>B)" using e\<delta> eA' EA H' by simp
    then show ?thesis using rS AB AC BC F by auto
  qed
qed

end

subsection \<open>The let-expression of \<open>Theorem_9_fails_let\<close> (note H22)\<close>

text \<open>The counterexample \<open>Theorem_9_fails_let\<close> of part 1: the let-expression
  \<open>let y = (a/u)\<cdot>y in (y/a)\<cdot>((y/b)\<cdot>id)\<close> (\<open>mlet\<close>, Section 3.4), that is \<open>M \<circ> ((N/y)\<cdot>id)\<close>, in the
  context \<open>\<forall>\<alpha>.{y : \<alpha>}{a : \<delta>\<^sub>1}{b : \<delta>\<^sub>2}\<rho>\<^sub>0\<close>, with the expected type
  \<open>{a : W(\<kappa> \<rightarrow> \<kappa>)}{b : W((\<kappa> \<rightarrow> \<kappa>) \<rightarrow> (\<kappa> \<rightarrow> \<kappa>))}{y : W(\<kappa> \<rightarrow> \<kappa>)}\<rho>\<^sub>0\<close>, where
  \<open>W(k) = {u : \<delta>\<^sub>1}{w : k}\<rho>\<^sub>t\<close>.  It is typable in part 1 too (\<open>let_ce_typing\<close> of part 1), but there
  every run of infer fails: in the extension \<open>(a/u)\<cdot>y\<close>, infer
  gives the instance of the type of \<open>y\<close> the type \<open>{u : \<gamma>}\<rho>\<close> with a fresh environment type variable
  \<open>\<rho>\<close>, which the closure of part 1 cannot quantify.  In part 2 the closure quantifies it, since it
  occurs only in the binding of \<open>y\<close> (note H22), and the two uses of \<open>y\<close> give the binding of \<open>w\<close>
  the types \<open>\<kappa> \<rightarrow> \<kappa>\<close> and \<open>(\<kappa> \<rightarrow> \<kappa>) \<rightarrow> (\<kappa> \<rightarrow> \<kappa>)\<close>.  The typing below quantifies in the same way the
  tail \<open>\<rho>\<^sub>t\<close> of \<open>W\<close>, with the general type variable of the binding of \<open>w\<close>.  The numbering is that of
  part 1: \<open>y = 0\<close>, \<open>a = 1\<close>, \<open>b = 2\<close>, \<open>u = 3\<close>, \<open>w = 4\<close>; \<open>\<alpha> = 0\<close>, \<open>\<delta>\<^sub>1 = 1\<close>, \<open>\<delta>\<^sub>2 = 2\<close>, \<open>\<kappa> = 3\<close>.\<close>

definition let_ce_rho0 :: evar where "let_ce_rho0 = EVar {|0, 1, 2|} 0"
definition let_ce_rhot :: evar where "let_ce_rhot = EVar {|3, 4|} 0"
definition let_ce_W :: "ty \<Rightarrow> envty" where "let_ce_W k = \<lbrace>3 : TVar 1\<rbrace> \<lbrace>4 : k\<rbrace> Env fmempty let_ce_rhot"
definition let_ce_E :: envty where
  "let_ce_E = \<lbrace>0 : TVar 0\<rbrace> \<lbrace>1 : TVar 1\<rbrace> \<lbrace>2 : TVar 2\<rbrace> Env fmempty let_ce_rho0"
definition let_ce_N :: trm where "let_ce_N = Extn (Var 1) 3 (Var 0)"
definition let_ce_M :: trm where "let_ce_M = Extn (Var 0) 1 (Extn (Var 0) 2 Id)"
definition let_ce_k :: ty where "let_ce_k = TVar 3 \<rightarrow> TVar 3"
definition let_ce_A :: ty where
  "let_ce_A = TEnv (\<lbrace>1 : TEnv (let_ce_W let_ce_k)\<rbrace> \<lbrace>2 : TEnv (let_ce_W (let_ce_k \<rightarrow> let_ce_k))\<rbrace>
     \<lbrace>0 : TEnv (let_ce_W let_ce_k)\<rbrace> Env fmempty let_ce_rho0)"
definition let_ce_V :: "(tvar + evar) fset" where
  "let_ce_V = {|Inl 0, Inl 1, Inl 2, Inl 3, Inr let_ce_rho0, Inr let_ce_rhot|}"

lemma let_ce_mlet: "Comp let_ce_M (Extn let_ce_N 0 Id) = mlet 0 let_ce_N let_ce_M"
  by (simp add: mlet_def)

lemma let_ce_rhot_rho0: "let_ce_rhot \<noteq> let_ce_rho0" and let_ce_rho0_rhot: "let_ce_rho0 \<noteq> let_ce_rhot"
proof -
  have "(0::var) |\<in>| pvar let_ce_rho0" and "(0::var) |\<notin>| pvar let_ce_rhot"
    by (simp_all add: let_ce_rho0_def let_ce_rhot_def)
  then show "let_ce_rhot \<noteq> let_ce_rho0" and "let_ce_rho0 \<noteq> let_ce_rhot" by auto
qed

lemma ftv_env_three:
  assumes "x \<noteq> y" and "x \<noteq> z" and "y \<noteq> z"
  shows "ftv_env (\<lbrace>x : A\<rbrace> \<lbrace>y : B\<rbrace> \<lbrace>z : C\<rbrace> Env fmempty \<rho>) = ftv A \<union> ftv B \<union> ftv C \<union> {Inr \<rho>}"
proof -
  have a: "ftv_env (\<lbrace>x : A\<rbrace> \<lbrace>y : B\<rbrace> \<lbrace>z : C\<rbrace> Env fmempty \<rho>) = ftv A \<union> ftv_env (\<lbrace>y : B\<rbrace> \<lbrace>z : C\<rbrace> Env fmempty \<rho>)"
    by (rule ftv_env_ext) (use assms in simp)
  have b: "ftv_env (\<lbrace>y : B\<rbrace> \<lbrace>z : C\<rbrace> Env fmempty \<rho>) = ftv B \<union> ftv_env (\<lbrace>z : C\<rbrace> Env fmempty \<rho>)"
    by (rule ftv_env_ext) (use assms in simp)
  show ?thesis unfolding a b ftv_single_env by auto
qed

lemma ftv_let_ce_W: "ftv_env (let_ce_W k) = insert (Inl 1) (insert (Inr let_ce_rhot) (ftv k))"
proof -
  have "ftv_env (\<lbrace>3 : TVar 1\<rbrace> \<lbrace>4 : k\<rbrace> Env fmempty let_ce_rhot) =
      ftv (TVar 1) \<union> ftv_env (\<lbrace>4 : k\<rbrace> Env fmempty let_ce_rhot)"
    by (rule ftv_env_ext) simp
  then show ?thesis by (auto simp: let_ce_W_def ftv_single_env)
qed

lemma ftv_let_ce_E: "ftv_env let_ce_E = {Inl 0, Inl 1, Inl 2, Inr let_ce_rho0}"
proof -
  have a: "ftv_env (\<lbrace>0 : TVar 0\<rbrace> \<lbrace>1 : TVar 1\<rbrace> \<lbrace>2 : TVar 2\<rbrace> Env fmempty let_ce_rho0) =
      ftv (TVar 0) \<union> ftv_env (\<lbrace>1 : TVar 1\<rbrace> \<lbrace>2 : TVar 2\<rbrace> Env fmempty let_ce_rho0)"
    by (rule ftv_env_ext) simp
  have b: "ftv_env (\<lbrace>1 : TVar 1\<rbrace> \<lbrace>2 : TVar 2\<rbrace> Env fmempty let_ce_rho0) =
      ftv (TVar 1) \<union> ftv_env (\<lbrace>2 : TVar 2\<rbrace> Env fmempty let_ce_rho0)"
    by (rule ftv_env_ext) simp
  show ?thesis unfolding let_ce_E_def a b by (auto simp: ftv_single_env)
qed

lemma let_ce_inv: "infer_inv {|Inl 0|} let_ce_E let_ce_A let_ce_V"
proof -
  note e1 = ftv_let_ce_E
  have e2: "ftv let_ce_A = {Inl 1, Inl 3, Inr let_ce_rhot, Inr let_ce_rho0}"
  proof -
    let ?T1 = "TEnv (let_ce_W let_ce_k)" and ?T2 = "TEnv (let_ce_W (let_ce_k \<rightarrow> let_ce_k))"
    have a: "ftv_env (\<lbrace>1 : ?T1\<rbrace> \<lbrace>2 : ?T2\<rbrace> \<lbrace>0 : ?T1\<rbrace> Env fmempty let_ce_rho0) =
        ftv ?T1 \<union> ftv_env (\<lbrace>2 : ?T2\<rbrace> \<lbrace>0 : ?T1\<rbrace> Env fmempty let_ce_rho0)"
      by (rule ftv_env_ext) simp
    have b: "ftv_env (\<lbrace>2 : ?T2\<rbrace> \<lbrace>0 : ?T1\<rbrace> Env fmempty let_ce_rho0) =
        ftv ?T2 \<union> ftv_env (\<lbrace>0 : ?T1\<rbrace> Env fmempty let_ce_rho0)"
      by (rule ftv_env_ext) simp
    show ?thesis unfolding let_ce_A_def ftv.simps(2) a b
      by (auto simp: ftv_single_env ftv_let_ce_W let_ce_k_def)
  qed
  have t: "tail_only (sforall_set {|Inl 0|} let_ce_E)" by (simp add: tail_only_sforall_set let_ce_E_def)
  show ?thesis
    unfolding infer_inv_def e1 e2 using t
    by (auto simp: let_ce_E_def let_ce_A_def let_ce_W_def let_ce_k_def let_ce_V_def let_ce_rho0_def
      let_ce_rhot_def)
qed

lemma let_ce_typing: "sforall_set {|Inl 0|} let_ce_E \<triangleright> Comp let_ce_M (Extn let_ce_N 0 Id) : let_ce_A"
proof -
  let ?\<epsilon> = "sforall_set {|Inl 0|} let_ce_E"
  have v\<epsilon>: "valid_senv ?\<epsilon>" by (simp add: let_ce_E_def let_ce_rho0_def)
  have t\<epsilon>: "tail_only ?\<epsilon>" by (simp add: tail_only_sforall_set let_ce_E_def)
  have inst: "sinst_env (tsingle 0 T) ?\<epsilon> = \<lbrace>0 : T\<rbrace> \<lbrace>1 : TVar 1\<rbrace> \<lbrace>2 : TVar 2\<rbrace> Env fmempty let_ce_rho0" for T
    by (simp add: sinst_env_sforall_set let_ce_E_def srestrict_def fmmap_fmupd)
  have vI: "valid_ty T \<Longrightarrow> valid_inst (tsingle 0 T)" for T
    by (rule valid_subst_inst) (simp add: valid_tsingle_iff)
  have t_a: "?\<epsilon> \<triangleright> Var 1 : TVar 1"
    by (rule sdtyping.Var[OF v\<epsilon> t\<epsilon> vI[of "TVar 0"]]) (simp_all add: inst)
  let ?H2 = "\<lbrace>4 : TVar 5 \<rightarrow> TVar 5\<rbrace> Env fmempty let_ce_rhot"
  have t_y: "?\<epsilon> \<triangleright> Var 0 : TEnv (\<lbrace>3 : TVar 7\<rbrace> ?H2)"
    by (rule sdtyping.Var[OF v\<epsilon> t\<epsilon> vI[of "TEnv (\<lbrace>3 : TVar 7\<rbrace> ?H2)"]])
      (simp_all add: inst let_ce_rhot_def)
  have tNv: "?\<epsilon> \<triangleright> let_ce_N : TEnv (let_ce_W (TVar 5 \<rightarrow> TVar 5))"
    unfolding let_ce_N_def by (rule sd_Extn'[OF t_a t_y refl]) (simp_all add: let_ce_W_def)
  have tId: "?\<epsilon> \<triangleright> Id : TEnv (\<lbrace>0 : TVar 6\<rbrace> \<lbrace>1 : TVar 1\<rbrace> \<lbrace>2 : TVar 2\<rbrace> Env fmempty let_ce_rho0)"
  proof -
    have "?\<epsilon> \<triangleright> Id : TEnv (sinst_env (tsingle 0 (TVar 6)) ?\<epsilon>)" by (rule sdtyping.Id[OF v\<epsilon> t\<epsilon> vI]) simp
    then show ?thesis by (simp only: inst)
  qed
  let ?HN = "\<lbrace>0 : TEnv (let_ce_W (TVar 5 \<rightarrow> TVar 5))\<rbrace> \<lbrace>1 : TVar 1\<rbrace> \<lbrace>2 : TVar 2\<rbrace> Env fmempty let_ce_rho0"
  have tN: "?\<epsilon> \<triangleright> Extn let_ce_N 0 Id : TEnv ?HN"
    by (rule sd_Extn'[OF tNv tId refl]) simp_all
  have F: "Ftv_env ?\<epsilon> = {Inl 1, Inl 2, Inr let_ce_rho0}"
    unfolding Ftv_sforall_set ftv_let_ce_E by auto
  have fW: "ftv (TEnv (let_ce_W (TVar 5 \<rightarrow> TVar 5))) = {Inl 1, Inl 5, Inr let_ce_rhot}"
    by (auto simp: ftv_let_ce_W)
  have fHN: "ftv_env ?HN = ftv (TEnv (let_ce_W (TVar 5 \<rightarrow> TVar 5))) \<union> ftv (TVar 1) \<union> ftv (TVar 2) \<union>
      {Inr let_ce_rho0}"
    by (rule ftv_env_three) simp_all
  have lk: "elookup ?HN z = (if 0 = z then Some (TEnv (let_ce_W (TVar 5 \<rightarrow> TVar 5)))
      else if 1 = z then Some (TVar 1) else if 2 = z then Some (TVar 2) else None)" for z
    by simp
  have cv: "clos_vars ?HN (Ftv_env ?\<epsilon>) = {Inl 5, Inr let_ce_rhot}"
  proof (rule set_eqI)
    fix v
    show "v \<in> clos_vars ?HN (Ftv_env ?\<epsilon>) \<longleftrightarrow> v \<in> {Inl 5, Inr let_ce_rhot}"
    proof
      assume v: "v \<in> clos_vars ?HN (Ftv_env ?\<epsilon>)"
      have "v \<in> ftv_env ?HN" using v by (rule clos_vars_ftv)
      then have v1: "v \<in> {Inl 1, Inl 5, Inr let_ce_rhot} \<union> {Inl 1} \<union> {Inl 2} \<union> {Inr let_ce_rho0}"
        unfolding fHN fW by simp
      have v2: "v \<notin> {Inl 1, Inl 2, Inr let_ce_rho0}" using v unfolding F by (simp add: clos_vars_def)
      show "v \<in> {Inl 5, Inr let_ce_rhot}" using v1 v2 by auto
    next
      assume "v \<in> {Inl 5, Inr let_ce_rhot}"
      then have v: "v = Inl 5 \<or> v = Inr let_ce_rhot" by simp
      have op: "one_place ?HN v"
      proof (rule one_place_bindI[of ?HN 0 "TEnv (let_ce_W (TVar 5 \<rightarrow> TVar 5))"])
        show "elookup ?HN 0 = Some (TEnv (let_ce_W (TVar 5 \<rightarrow> TVar 5)))" by simp
        show "v \<in> ftv (TEnv (let_ce_W (TVar 5 \<rightarrow> TVar 5)))" using v fW by auto
        show "v \<noteq> Inr (erow ?HN)" using v let_ce_rhot_rho0 by auto
      next
        fix y B
        assume "elookup ?HN y = Some B" and "y \<noteq> 0"
        then have "B = TVar 1 \<or> B = TVar 2" by (simp only: lk) (auto split: if_splits)
        then show "v \<notin> ftv B" using v by auto
      qed
      moreover have "v \<notin> Ftv_env ?\<epsilon>" using v let_ce_rhot_rho0 by (auto simp: F)
      ultimately show "v \<in> clos_vars ?HN (Ftv_env ?\<epsilon>)" by (simp add: clos_vars_def)
    qed
  qed
  let ?Bs = "{|Inl 5, Inr let_ce_rhot|}"
  have cl: "closure ?HN (Ftv_env ?\<epsilon>) = sforall_set ?Bs ?HN"
  proof -
    have "clos_vars ?HN (Ftv_env ?\<epsilon>) = fset ?Bs" using cv by simp
    then show ?thesis unfolding closure_sforall_set by (simp only: fset_inverse)
  qed
  let ?\<epsilon>2 = "sforall_set ?Bs ?HN"
  have v2: "valid_senv ?\<epsilon>2" by (simp add: let_ce_rho0_def let_ce_rhot_def let_ce_W_def)
  have t2: "tail_only ?\<epsilon>2"
    using let_ce_rhot_rho0 let_ce_rho0_rhot by (simp add: tail_only_sforall_set)
  have inst2: "sinst_env (tsingle 5 k) ?\<epsilon>2 =
      \<lbrace>0 : TEnv (let_ce_W (k \<rightarrow> k))\<rbrace> \<lbrace>1 : TVar 1\<rbrace> \<lbrace>2 : TVar 2\<rbrace> Env fmempty let_ce_rho0" for k
    using let_ce_rhot_rho0 let_ce_rho0_rhot
    by (simp add: sinst_env_sforall_set srestrict_def let_ce_W_def fmmap_fmupd)
  have vI5: "valid_ty k \<Longrightarrow> valid_inst (tsingle 5 k)" for k
    by (rule valid_subst_inst) (simp add: valid_tsingle_iff)
  have lkY: "elookup (sinst_env (tsingle 5 k) ?\<epsilon>2) 0 = Some (TEnv (let_ce_W (k \<rightarrow> k)))" for k
    unfolding inst2 by simp
  have tY1: "?\<epsilon>2 \<triangleright> Var 0 : TEnv (let_ce_W let_ce_k)"
    unfolding let_ce_k_def by (rule sdtyping.Var[OF v2 t2 vI5 lkY]) simp
  have tY2: "?\<epsilon>2 \<triangleright> Var 0 : TEnv (let_ce_W (let_ce_k \<rightarrow> let_ce_k))"
    unfolding let_ce_k_def by (rule sdtyping.Var[OF v2 t2 vI5 lkY]) simp
  have tId2: "?\<epsilon>2 \<triangleright> Id : TEnv (\<lbrace>2 : TVar 2\<rbrace> (\<lbrace>0 : TEnv (let_ce_W let_ce_k)\<rbrace> \<lbrace>1 : TVar 1\<rbrace> Env fmempty let_ce_rho0))"
  proof -
    have e: "sinst_env (tsingle 5 (TVar 3)) ?\<epsilon>2 =
        \<lbrace>2 : TVar 2\<rbrace> (\<lbrace>0 : TEnv (let_ce_W let_ce_k)\<rbrace> \<lbrace>1 : TVar 1\<rbrace> Env fmempty let_ce_rho0)"
      unfolding inst2 let_ce_k_def by (rule env_eqI) auto
    have "?\<epsilon>2 \<triangleright> Id : TEnv (sinst_env (tsingle 5 (TVar 3)) ?\<epsilon>2)" by (rule sdtyping.Id[OF v2 t2 vI5]) simp
    then show ?thesis by (simp only: e)
  qed
  have tIn: "?\<epsilon>2 \<triangleright> Extn (Var 0) 2 Id :
      TEnv (\<lbrace>2 : TEnv (let_ce_W (let_ce_k \<rightarrow> let_ce_k))\<rbrace> (\<lbrace>0 : TEnv (let_ce_W let_ce_k)\<rbrace> \<lbrace>1 : TVar 1\<rbrace> Env fmempty let_ce_rho0))"
    by (rule sd_Extn'[OF tY2 tId2 refl]) simp_all
  have eIn: "\<lbrace>2 : TEnv (let_ce_W (let_ce_k \<rightarrow> let_ce_k))\<rbrace> (\<lbrace>0 : TEnv (let_ce_W let_ce_k)\<rbrace> \<lbrace>1 : TVar 1\<rbrace> Env fmempty let_ce_rho0) =
      \<lbrace>1 : TVar 1\<rbrace> (\<lbrace>2 : TEnv (let_ce_W (let_ce_k \<rightarrow> let_ce_k))\<rbrace> \<lbrace>0 : TEnv (let_ce_W let_ce_k)\<rbrace> Env fmempty let_ce_rho0)"
    by (rule env_eqI) auto
  have tM: "?\<epsilon>2 \<triangleright> let_ce_M : let_ce_A"
    unfolding let_ce_M_def let_ce_A_def by (rule sd_Extn'[OF tY1 tIn eIn]) simp_all
  show ?thesis
  proof (rule sdtyping.Comp)
    show "?\<epsilon> \<triangleright> Extn let_ce_N 0 Id : TEnv ?HN" by (rule tN)
    show "closure ?HN (Ftv_env ?\<epsilon>) \<triangleright> let_ce_M : let_ce_A" unfolding cl by (rule tM)
  qed
qed

theorem Theorem_9_let:
  shows "\<exists>r. infer {|Inl 0|} let_ce_E (Comp let_ce_M (Extn let_ce_N 0 Id)) let_ce_A let_ce_V r"
    and "infer {|Inl 0|} let_ce_E (Comp let_ce_M (Extn let_ce_N 0 Id)) let_ce_A let_ce_V r \<Longrightarrow>
      \<exists>\<theta> V' \<mu>. r = Some (\<theta>, V') \<and> valid_subst \<mu> \<and>
        (\<forall>v \<in> (ftv_env let_ce_E - fset {|Inl 0|}) \<union> ftv let_ce_A. tsubst \<mu> (vimg \<theta> v) = var_ty v)"
proof -
  show "\<exists>r. infer {|Inl 0|} let_ce_E (Comp let_ce_M (Extn let_ce_N 0 Id)) let_ce_A let_ce_V r"
    using let_ce_inv by (rule Theorem_6)
  show "\<exists>\<theta> V' \<mu>. r = Some (\<theta>, V') \<and> valid_subst \<mu> \<and>
      (\<forall>v \<in> (ftv_env let_ce_E - fset {|Inl 0|}) \<union> ftv let_ce_A. tsubst \<mu> (vimg \<theta> v) = var_ty v)"
    if "infer {|Inl 0|} let_ce_E (Comp let_ce_M (Extn let_ce_N 0 Id)) let_ce_A let_ce_V r"
    using let_ce_inv let_ce_typing that by (rule Theorem_9_id(2))
qed

subsection \<open>The closed program \<open>Q\<close> (note H22)\<close>

text \<open>The closed term \<open>Q = \<lambda>e\<^sub>1.\<lambda>e\<^sub>2.\<lambda>z.(K \<circ> ((L/z)\<cdot>id))\<close> of section 3.3 of
  \<^verbatim>\<open>PRINCIPAL_TYPING.md\<close>, with \<open>L = \<lambda>e\<^sub>1.(id \<circ> e\<^sub>1)\<close> and \<open>K = (y \<circ> (z e\<^sub>1))(y \<circ> (z e\<^sub>2))\<close>, typed from the
  empty context \<open>\<rho>\<^sub>0\<close> (\<open>PVar(\<rho>\<^sub>0) = \<emptyset>\<close>) with the expected type \<open>\<alpha>\<close>.  \<open>K \<circ> ((L/z)\<cdot>id)\<close> is
  \<open>let z = L in K\<close>.  In part 1, \<open>Q\<close> has no principal typing, and every run of infer on it fails: the
  principal type \<open>\<rho>\<^sub>q \<rightarrow> \<rho>\<^sub>q\<close> of \<open>L\<close> has no general type variable, so the closure of part 1
  quantifies nothing, and the two uses of \<open>z\<close> give \<open>e\<^sub>1\<close> and \<open>e\<^sub>2\<close> the same type.  (Part 1 formalized
  the variant \<open>Q'\<close> of theory \<open>No_Principal\<close>.)  \<open>Q\<close> is typable in part 1 too, with a closure that
  quantifies a general type variable of the argument type of \<open>L\<close>.  In part 2 the closure can also
  quantify environment type variables; here it quantifies \<open>\<rho>\<^sub>q\<close>, which occurs only in the binding
  of \<open>z\<close> and not in the context (note H22), and the two uses of \<open>z\<close> instantiate it separately.  By Theorems 9 and 10, every run of infer succeeds, and the result
  is principal.  Variables: \<open>e\<^sub>1 = 1\<close>, \<open>e\<^sub>2 = 2\<close>,
  \<open>z = 4\<close>, \<open>y = 6\<close>; the typing gives \<open>e\<^sub>1\<close> and \<open>e\<^sub>2\<close> the types \<open>H\<^sub>1 = {y : \<kappa>\<^sub>2 \<rightarrow> \<kappa>\<^sub>3}\<rho>\<close> and
  \<open>H\<^sub>2 = {y : \<kappa>\<^sub>2}\<rho>\<close> (\<open>\<kappa>\<^sub>2 = 21\<close>, \<open>\<kappa>\<^sub>3 = 22\<close>).\<close>

definition pq_L :: trm where "pq_L = Lam 1 (Comp Id (Var 1))"
definition pq_K :: trm where
  "pq_K = App (Comp (Var 6) (App (Var 4) (Var 1))) (Comp (Var 6) (App (Var 4) (Var 2)))"
definition pq_body :: trm where "pq_body = Comp pq_K (Extn pq_L 4 Id)"
definition pq_Q :: trm where "pq_Q = Lam 1 (Lam 2 (Lam 4 pq_body))"

lemma pq_body_mlet: "pq_body = mlet 4 pq_L pq_K"
  by (simp add: pq_body_def mlet_def)

definition pq_rho0 :: evar where "pq_rho0 = EVar {||} 0"
definition pq_rho1 :: evar where "pq_rho1 = EVar {|1, 2, 4|} 1"
definition pq_rho :: evar where "pq_rho = EVar {|6|} 2"
definition pq_rhoq :: evar where "pq_rhoq = EVar {||} 3"
definition pq_H1 :: envty where "pq_H1 = \<lbrace>6 : TVar 21 \<rightarrow> TVar 22\<rbrace> Env fmempty pq_rho"
definition pq_H2 :: envty where "pq_H2 = \<lbrace>6 : TVar 21\<rbrace> Env fmempty pq_rho"
definition pq_TL :: ty where "pq_TL = TEnv (Env fmempty pq_rhoq) \<rightarrow> TEnv (Env fmempty pq_rhoq)"
definition pq_H0 :: envty where "pq_H0 = \<lbrace>2 : TEnv pq_H2\<rbrace> \<lbrace>1 : TEnv pq_H1\<rbrace> Env fmempty pq_rho1"

lemma pq_rho_neq [simp]:
  "pq_rhoq \<noteq> pq_rho" "pq_rhoq \<noteq> pq_rho1" "pq_rho \<noteq> pq_rhoq" "pq_rho1 \<noteq> pq_rhoq"
  "pq_rho \<noteq> pq_rho1" "pq_rho1 \<noteq> pq_rho"
  by (simp_all add: pq_rho_def pq_rho1_def pq_rhoq_def)

lemma valid_pq_H [simp]: "valid_env pq_H1" "valid_env pq_H2"
  by (simp_all add: pq_H1_def pq_H2_def pq_rho_def)

lemma ftv_pq_H: "ftv_env pq_H1 = {Inr pq_rho, Inl 21, Inl 22}" "ftv_env pq_H2 = {Inr pq_rho, Inl 21}"
  unfolding pq_H1_def pq_H2_def ftv_single_env by auto

lemma ftv_pq_H0: "ftv_env pq_H0 = {Inr pq_rho, Inl 21, Inl 22, Inr pq_rho1}"
proof -
  have a: "ftv_env (\<lbrace>2 : TEnv pq_H2\<rbrace> \<lbrace>1 : TEnv pq_H1\<rbrace> Env fmempty pq_rho1) =
      ftv (TEnv pq_H2) \<union> ftv_env (\<lbrace>1 : TEnv pq_H1\<rbrace> Env fmempty pq_rho1)"
    by (rule ftv_env_ext) simp
  show ?thesis unfolding pq_H0_def a ftv_single_env ftv.simps(2) ftv_pq_H by auto
qed

text \<open>The typing of \<open>L\<close>, in the context of the body of \<open>Q\<close>: \<open>L : \<rho>\<^sub>q \<rightarrow> \<rho>\<^sub>q\<close>.\<close>

lemma pq_L_typing: "smono_env (\<lbrace>4 : TVar 30\<rbrace> pq_H0) \<triangleright> pq_L : pq_TL"
proof -
  let ?E4 = "\<lbrace>4 : TVar 30\<rbrace> \<lbrace>2 : TEnv pq_H2\<rbrace> Env fmempty pq_rho1"
  have e: "\<lbrace>4 : TVar 30\<rbrace> pq_H0 = \<lbrace>1 : TEnv pq_H1\<rbrace> ?E4" by (rule env_eqI) (auto simp: pq_H0_def)
  let ?Bq = "\<lbrace>1 : TEnv (Env fmempty pq_rhoq)\<rbrace> ?E4"
  have vBq: "valid_env ?Bq" by (simp add: pq_rho1_def)
  have t1: "smono_env ?Bq \<triangleright> Var 1 : TEnv (Env fmempty pq_rhoq)" using vBq by (rule sd_Var_mono) simp
  have inF: "Inr pq_rhoq \<in> Ftv_env (smono_env ?Bq)"
  proof -
    have "elookup ?Bq 1 = Some (TEnv (Env fmempty pq_rhoq))" by simp
    then have s: "ftv (TEnv (Env fmempty pq_rhoq)) \<subseteq> ftv_env ?Bq" by (rule ftv_elookup_subset)
    have "Inr pq_rhoq \<in> ftv (TEnv (Env fmempty pq_rhoq))" by simp
    with s show ?thesis unfolding Ftv_env_smono by blast
  qed
  have cv: "clos_vars (Env fmempty pq_rhoq) (Ftv_env (smono_env ?Bq)) = {}"
  proof -
    have False if v: "v \<in> clos_vars (Env fmempty pq_rhoq) (Ftv_env (smono_env ?Bq))" for v
    proof -
      have "v \<in> ftv_env (Env fmempty pq_rhoq)" using v by (rule clos_vars_ftv)
      then have "v = Inr pq_rhoq" by simp
      with v inF show False by (simp add: clos_vars_def)
    qed
    then show ?thesis by blast
  qed
  have tId: "closure (Env fmempty pq_rhoq) (Ftv_env (smono_env ?Bq)) \<triangleright> Id : TEnv (Env fmempty pq_rhoq)"
    unfolding closure_empty[OF cv] by (rule sd_Id_mono) simp
  have tC: "smono_env ?Bq \<triangleright> Comp Id (Var 1) : TEnv (Env fmempty pq_rhoq)" using t1 tId by (rule sdtyping.Comp)
  have "smono_env (\<lbrace>1 : TEnv pq_H1\<rbrace> ?E4) \<triangleright> Lam 1 (Comp Id (Var 1)) : pq_TL"
    unfolding pq_TL_def by (rule sd_Lam_mono[OF tC]) simp
  then show ?thesis unfolding e pq_L_def .
qed

text \<open>The closure of the let quantifies \<open>\<rho>\<^sub>q\<close> only: it occurs only in the binding of \<open>z\<close>, and the
  other variables are in the context (note H22).\<close>

lemma pq_clos_vars: "clos_vars (\<lbrace>4 : pq_TL\<rbrace> pq_H0) (Ftv_env (smono_env (\<lbrace>4 : TVar 30\<rbrace> pq_H0))) = {Inr pq_rhoq}"
proof -
  have n4: "4 |\<notin>| edom pq_H0" by (simp add: pq_H0_def)
  have fN: "ftv_env (\<lbrace>4 : pq_TL\<rbrace> pq_H0) = ftv pq_TL \<union> ftv_env pq_H0" using n4 by (rule ftv_env_ext)
  have fB: "ftv_env (\<lbrace>4 : TVar 30\<rbrace> pq_H0) = ftv (TVar 30) \<union> ftv_env pq_H0" using n4 by (rule ftv_env_ext)
  have fL: "ftv pq_TL = {Inr pq_rhoq}" by (simp add: pq_TL_def)
  show ?thesis
  proof (rule set_eqI)
    fix v
    let ?HN = "\<lbrace>4 : pq_TL\<rbrace> pq_H0" and ?F = "Ftv_env (smono_env (\<lbrace>4 : TVar 30\<rbrace> pq_H0))"
    show "v \<in> clos_vars ?HN ?F \<longleftrightarrow> v \<in> {Inr pq_rhoq}"
    proof
      assume v: "v \<in> clos_vars ?HN ?F"
      then have "v \<in> ftv_env ?HN" by (rule clos_vars_ftv)
      moreover have "v \<notin> ?F" using v by (simp add: clos_vars_def)
      ultimately show "v \<in> {Inr pq_rhoq}" using fN fB fL by auto
    next
      assume "v \<in> {Inr pq_rhoq}"
      then have v: "v = Inr pq_rhoq" by simp
      have "one_place ?HN (Inr pq_rhoq)"
      proof (rule one_place_bindI[of ?HN 4 pq_TL])
        show "elookup ?HN 4 = Some pq_TL" by simp
        show "Inr pq_rhoq \<in> ftv pq_TL" by (simp add: fL)
        show "Inr pq_rhoq \<noteq> Inr (erow ?HN)" by (simp add: pq_H0_def)
      next
        fix y B
        assume yB: "elookup ?HN y = Some B" and y4: "y \<noteq> 4"
        then have "elookup pq_H0 y = Some B" by simp
        then have "ftv B \<subseteq> ftv_env pq_H0" by (rule ftv_elookup_subset)
        then show "Inr pq_rhoq \<notin> ftv B" by (auto simp: ftv_pq_H0)
      qed
      moreover have "Inr pq_rhoq \<notin> ?F" using fB by (simp add: ftv_pq_H0)
      ultimately show "v \<in> clos_vars ?HN ?F" by (simp add: v clos_vars_def)
    qed
  qed
qed

text \<open>The typing of the body \<open>K \<circ> ((L/z)\<cdot>id)\<close>, in the context
  \<open>{z : \<beta>\<^sub>3\<^sub>0}{e\<^sub>2 : H\<^sub>2}{e\<^sub>1 : H\<^sub>1}\<rho>\<^sub>1\<close>.\<close>

lemma pq_body_typing: "smono_env (\<lbrace>4 : TVar 30\<rbrace> pq_H0) \<triangleright> pq_body : TVar 22"
proof -
  let ?B0 = "\<lbrace>4 : TVar 30\<rbrace> pq_H0" and ?HN = "\<lbrace>4 : pq_TL\<rbrace> pq_H0"
  have vH0: "valid_env pq_H0" by (simp add: pq_H0_def pq_rho1_def)
  have vB0: "valid_env ?B0" using vH0 by (simp add: pq_H0_def pq_rho1_def)
  have tId0: "smono_env ?B0 \<triangleright> Id : TEnv ?B0" using vB0 by (rule sd_Id_mono)
  have tN: "smono_env ?B0 \<triangleright> Extn pq_L 4 Id : TEnv ?HN"
    by (rule sd_Extn'[OF pq_L_typing tId0 refl]) (simp_all add: pq_H0_def)
  let ?\<epsilon>2 = "sforall_set {|Inr pq_rhoq|} ?HN"
  have cl: "closure ?HN (Ftv_env (smono_env ?B0)) = ?\<epsilon>2"
    unfolding closure_sforall_set pq_clos_vars Abs_fset_singleton ..
  have vN: "valid_env ?HN" using vH0 by (simp add: pq_H0_def pq_rho1_def pq_TL_def)
  have v2: "valid_senv ?\<epsilon>2" using vN by simp
  have t2: "tail_only ?\<epsilon>2" by (simp add: tail_only_sforall_set pq_H0_def)
  have vI: "valid_inst (esingle pq_rhoq H)" if "valid_env H" for H
    by (rule valid_subst_inst) (simp add: valid_esingle_iff that pq_rhoq_def)
  have lk4: "elookup (sinst_env (esingle pq_rhoq H) ?\<epsilon>2) 4 = Some (TEnv H \<rightarrow> TEnv H)" for H
    by (simp add: sinst_env_sforall_set elookup_esubst srestrict_def pq_H0_def pq_TL_def)
  have lk1: "elookup (sinst_env (esingle pq_rhoq H) ?\<epsilon>2) 1 = Some (TEnv pq_H1)" for H
    by (simp add: sinst_env_sforall_set elookup_esubst srestrict_def pq_H0_def pq_H1_def fmmap_fmupd)
  have lk2: "elookup (sinst_env (esingle pq_rhoq H) ?\<epsilon>2) 2 = Some (TEnv pq_H2)" for H
    by (simp add: sinst_env_sforall_set elookup_esubst srestrict_def pq_H0_def pq_H2_def fmmap_fmupd)
  have F2: "ftv_env pq_H1 \<union> ftv_env pq_H2 \<subseteq> Ftv_env ?\<epsilon>2"
  proof -
    have e1: "Ftv_env ?\<epsilon>2 = ftv_env ?HN - {Inr pq_rhoq}" by (simp only: Ftv_sforall_set) simp
    have e2: "ftv_env ?HN = ftv pq_TL \<union> ftv_env pq_H0" by (rule ftv_env_ext) (simp add: pq_H0_def)
    show ?thesis unfolding e1 e2 ftv_pq_H0 ftv_pq_H by auto
  qed
  have F2a: "ftv_env pq_H1 \<subseteq> Ftv_env ?\<epsilon>2" and F2b: "ftv_env pq_H2 \<subseteq> Ftv_env ?\<epsilon>2" using F2 by blast+
  have clH: "closure H (Ftv_env ?\<epsilon>2) = smono_env H" if H: "ftv_env H \<subseteq> Ftv_env ?\<epsilon>2" for H
  proof (rule closure_empty)
    show "clos_vars H (Ftv_env ?\<epsilon>2) = {}"
    proof -
      have False if v: "v \<in> clos_vars H (Ftv_env ?\<epsilon>2)" for v
      proof -
        have "v \<in> ftv_env H" using v by (rule clos_vars_ftv)
        with H have "v \<in> Ftv_env ?\<epsilon>2" by blast
        with v show False by (simp add: clos_vars_def)
      qed
      then show ?thesis by blast
    qed
  qed
  have t41: "?\<epsilon>2 \<triangleright> Var 4 : TEnv pq_H1 \<rightarrow> TEnv pq_H1" by (rule sdtyping.Var[OF v2 t2 vI lk4]) simp
  have t1: "?\<epsilon>2 \<triangleright> Var 1 : TEnv pq_H1" by (rule sdtyping.Var[OF v2 t2 vI[of pq_H1] lk1]) simp
  have t42: "?\<epsilon>2 \<triangleright> Var 4 : TEnv pq_H2 \<rightarrow> TEnv pq_H2" by (rule sdtyping.Var[OF v2 t2 vI lk4]) simp
  have t2': "?\<epsilon>2 \<triangleright> Var 2 : TEnv pq_H2" by (rule sdtyping.Var[OF v2 t2 vI[of pq_H2] lk2]) simp
  have tz1: "?\<epsilon>2 \<triangleright> App (Var 4) (Var 1) : TEnv pq_H1" using t41 t1 by (rule sdtyping.App)
  have tz2: "?\<epsilon>2 \<triangleright> App (Var 4) (Var 2) : TEnv pq_H2" using t42 t2' by (rule sdtyping.App)
  have ty1: "closure pq_H1 (Ftv_env ?\<epsilon>2) \<triangleright> Var 6 : TVar 21 \<rightarrow> TVar 22"
    unfolding clH[OF F2a] by (rule sd_Var_mono) (simp_all add: pq_H1_def pq_rho_def)
  have ty2: "closure pq_H2 (Ftv_env ?\<epsilon>2) \<triangleright> Var 6 : TVar 21"
    unfolding clH[OF F2b] by (rule sd_Var_mono) (simp_all add: pq_H2_def pq_rho_def)
  have tc1: "?\<epsilon>2 \<triangleright> Comp (Var 6) (App (Var 4) (Var 1)) : TVar 21 \<rightarrow> TVar 22" using tz1 ty1 by (rule sdtyping.Comp)
  have tc2: "?\<epsilon>2 \<triangleright> Comp (Var 6) (App (Var 4) (Var 2)) : TVar 21" using tz2 ty2 by (rule sdtyping.Comp)
  have tK: "?\<epsilon>2 \<triangleright> pq_K : TVar 22" unfolding pq_K_def using tc1 tc2 by (rule sdtyping.App)
  show ?thesis
    unfolding pq_body_def by (rule sdtyping.Comp[OF tN]) (simp only: cl tK)
qed

text \<open>The typing of \<open>Q\<close>, in the instance \<open>{e\<^sub>1 : \<beta>\<^sub>1\<^sub>1}{e\<^sub>2 : \<beta>\<^sub>1\<^sub>2}{z : \<beta>\<^sub>1\<^sub>4}\<rho>\<^sub>1\<close> of the empty context:
  the \<open>\<lambda>\<close>'s put the bindings that rule Lam\<open>\<triangleright>\<close> needs.\<close>

definition pq_G0 :: envty where "pq_G0 = \<lbrace>1 : TVar 11\<rbrace> \<lbrace>2 : TVar 12\<rbrace> \<lbrace>4 : TVar 14\<rbrace> Env fmempty pq_rho1"
definition pq_TQ :: ty where "pq_TQ = TEnv pq_H1 \<rightarrow> TEnv pq_H2 \<rightarrow> TVar 30 \<rightarrow> TVar 22"

lemma pq_Q_typing: "smono_env pq_G0 \<triangleright> pq_Q : pq_TQ"
proof -
  have t3: "smono_env (\<lbrace>4 : TVar 14\<rbrace> pq_H0) \<triangleright> Lam 4 pq_body : TVar 30 \<rightarrow> TVar 22"
    by (rule sd_Lam_mono[OF pq_body_typing]) simp
  let ?E3 = "\<lbrace>4 : TVar 14\<rbrace> \<lbrace>1 : TEnv pq_H1\<rbrace> Env fmempty pq_rho1"
  have e3: "\<lbrace>4 : TVar 14\<rbrace> pq_H0 = \<lbrace>2 : TEnv pq_H2\<rbrace> ?E3" by (rule env_eqI) (auto simp: pq_H0_def)
  have t2: "smono_env (\<lbrace>2 : TVar 12\<rbrace> ?E3) \<triangleright> Lam 2 (Lam 4 pq_body) : TEnv pq_H2 \<rightarrow> TVar 30 \<rightarrow> TVar 22"
    by (rule sd_Lam_mono[OF t3[unfolded e3]]) simp
  let ?E2 = "\<lbrace>2 : TVar 12\<rbrace> \<lbrace>4 : TVar 14\<rbrace> Env fmempty pq_rho1"
  have e2: "\<lbrace>2 : TVar 12\<rbrace> ?E3 = \<lbrace>1 : TEnv pq_H1\<rbrace> ?E2" by (rule env_eqI) auto
  have "smono_env (\<lbrace>1 : TVar 11\<rbrace> ?E2) \<triangleright> Lam 1 (Lam 2 (Lam 4 pq_body)) : pq_TQ"
    unfolding pq_TQ_def by (rule sd_Lam_mono[OF t2[unfolded e2]]) simp
  then show ?thesis unfolding pq_G0_def pq_Q_def .
qed

text \<open>Theorem 9 for \<open>Q\<close> and the empty context: every run of infer succeeds, the result is a
  typing, and it is more general than the typing \<open>pq_Q_typing\<close>.\<close>

theorem Theorem_9_Q:
  assumes V: "Inr pq_rho0 |\<in>| V" "Inl 0 |\<in>| V"
  shows "\<exists>r. infer {||} (Env fmempty pq_rho0) pq_Q (TVar 0) V r"
    and "infer {||} (Env fmempty pq_rho0) pq_Q (TVar 0) V r \<Longrightarrow> \<exists>\<theta> V' \<mu>. r = Some (\<theta>, V') \<and>
      smono_env (snd \<theta> pq_rho0) \<triangleright> pq_Q : fst \<theta> 0 \<and>
      valid_subst \<mu> \<and> esubst \<mu> (snd \<theta> pq_rho0) = pq_G0 \<and> tsubst \<mu> (fst \<theta> 0) = pq_TQ"
proof -
  let ?E = "Env fmempty pq_rho0"
  have inv: "infer_inv {||} ?E (TVar 0) V" using V by (simp add: infer_inv_def)
  show "\<exists>r. infer {||} ?E pq_Q (TVar 0) V r" using inv by (rule Theorem_6)
  let ?\<tau> = "((fst id_subst)(0 := pq_TQ), (snd id_subst)(pq_rho0 := pq_G0))"
  have vG: "valid_env pq_G0" by (simp add: pq_G0_def pq_rho1_def)
  have va: "valid_subst ((fst id_subst)(0 := pq_TQ), snd id_subst)"
    by (rule valid_subst_fst[where S = "{0}", OF valid_id_subst]) (simp_all add: pq_TQ_def)
  have v\<tau>: "valid_subst ?\<tau>"
    using valid_subst_snd_upd[OF va vG] by (simp add: pq_rho0_def)
  have As\<tau>: "\<forall>v \<in> fset {||}. v \<notin> svar ?\<tau>" by simp
  have ty: "ssubst_env ?\<tau> (sforall_set {||} ?E) \<triangleright> pq_Q : tsubst ?\<tau> (TVar 0)"
    using pq_Q_typing by (simp only: ssubst_sforall_empty_var) (simp add: id_subst_def)
  show "\<exists>\<theta> V' \<mu>. r = Some (\<theta>, V') \<and> smono_env (snd \<theta> pq_rho0) \<triangleright> pq_Q : fst \<theta> 0 \<and> valid_subst \<mu> \<and>
      esubst \<mu> (snd \<theta> pq_rho0) = pq_G0 \<and> tsubst \<mu> (fst \<theta> 0) = pq_TQ"
    if run: "infer {||} ?E pq_Q (TVar 0) V r"
  proof -
    obtain \<theta> V' where rS: "r = Some (\<theta>, V')"
      and t: "ssubst_env \<theta> (sforall_set {||} ?E) \<triangleright> pq_Q : tsubst \<theta> (TVar 0)"
      and pr: "\<forall>\<tau>'. valid_subst \<tau>' \<longrightarrow> (\<forall>v \<in> fset {||}. v \<notin> svar \<tau>') \<longrightarrow>
        ssubst_env \<tau>' (sforall_set {||} ?E) \<triangleright> pq_Q : tsubst \<tau>' (TVar 0) \<longrightarrow>
        (\<exists>\<mu>. valid_subst \<mu> \<and> (\<forall>v \<in> (ftv_env ?E - fset {||}) \<union> ftv (TVar 0). vimg \<tau>' v = tsubst \<mu> (vimg \<theta> v)))"
      using infer_principal[OF inv run v\<tau> As\<tau> ty] by blast
    have t': "smono_env (snd \<theta> pq_rho0) \<triangleright> pq_Q : fst \<theta> 0"
      using t by (simp only: ssubst_sforall_empty_var tsubst_TVar')
    obtain \<mu> where v\<mu>: "valid_subst \<mu>"
      and m: "\<forall>v \<in> (ftv_env ?E - fset {||}) \<union> ftv (TVar 0). vimg ?\<tau> v = tsubst \<mu> (vimg \<theta> v)"
      using pr v\<tau> As\<tau> ty by blast
    have "vimg ?\<tau> (Inr pq_rho0) = tsubst \<mu> (vimg \<theta> (Inr pq_rho0))" using m by simp
    then have e1: "esubst \<mu> (snd \<theta> pq_rho0) = pq_G0" by (simp add: id_subst_def)
    have "vimg ?\<tau> (Inl 0) = tsubst \<mu> (vimg \<theta> (Inl 0))" using m by simp
    then have e2: "tsubst \<mu> (fst \<theta> 0) = pq_TQ" by (simp add: id_subst_def)
    show ?thesis using rS t' v\<mu> e1 e2 by blast
  qed
qed

text \<open>Theorem 10 for \<open>Q\<close> and the empty context \<open>\<Gamma> = \<rho>\<^sub>0\<close>: the \<open>\<turnstile>\<close>-typing of \<open>Q\<close> is given by
  Lemma 4, and \<open>collect(\<Gamma>) = \<rho>\<^sub>0\<close>.\<close>

lemma epsubst_empty_ctx: "epsubst \<tau> (EP fmempty (PFree \<rho>)) = dist (smono_env (snd \<tau> \<rho>))"
  by (cases "snd \<tau> \<rho>") simp

theorem Theorem_10_Q:
  assumes V: "Inr pq_rho0 |\<in>| V" "Inl 0 |\<in>| V"
  shows "\<exists>r. infer {||} (Env fmempty pq_rho0) pq_Q (TVar 0) V r"
    and "infer {||} (Env fmempty pq_rho0) pq_Q (TVar 0) V r \<Longrightarrow> \<exists>\<theta> V' \<mu>. r = Some (\<theta>, V') \<and>
      valid_subst \<mu> \<and> (\<forall>v \<in> (ftv_env (Env fmempty pq_rho0) - fset {||}) \<union> ftv (TVar 0).
        vimg ((fst id_subst)(0 := pq_TQ), (snd id_subst)(pq_rho0 := pq_G0)) v = tsubst \<mu> (vimg \<theta> v))"
proof -
  let ?E = "Env fmempty pq_rho0" and ?\<Gamma> = "EP fmempty (PFree pq_rho0)"
  let ?\<tau> = "((fst id_subst)(0 := pq_TQ), (snd id_subst)(pq_rho0 := pq_G0))"
  have inv: "infer_inv {||} ?E (TVar 0) V" using V by (simp add: infer_inv_def)
  have vG: "valid_env pq_G0" by (simp add: pq_G0_def pq_rho1_def)
  have va: "valid_subst ((fst id_subst)(0 := pq_TQ), snd id_subst)"
    by (rule valid_subst_fst[where S = "{0}", OF valid_id_subst]) (simp_all add: pq_TQ_def)
  have v\<tau>: "valid_subst ?\<tau>"
    using valid_subst_snd_upd[OF va vG] by (simp add: pq_rho0_def)
  have As\<tau>: "\<forall>v \<in> fset {||}. v \<notin> svar ?\<tau>" by simp
  have ty: "epsubst ?\<tau> ?\<Gamma> \<turnstile> pq_Q : ug (smono (tsubst ?\<tau> (TVar 0)))"
  proof -
    have "dist (smono_env pq_G0) \<turnstile> pq_Q : ug (smono pq_TQ)" using pq_Q_typing by (rule Lemma_4)
    moreover have "epsubst ?\<tau> ?\<Gamma> = dist (smono_env pq_G0)"
    proof -
      have "epsubst ?\<tau> ?\<Gamma> = dist (smono_env (snd ?\<tau> pq_rho0))" by (rule epsubst_empty_ctx)
      then show ?thesis by simp
    qed
    ultimately show ?thesis by (simp add: id_subst_def)
  qed
  have coll: "sforall_set {||} ?E \<preceq>\<^sub>e qcollect ?\<Gamma>"
  proof -
    have "qcollect ?\<Gamma> = sforall_set {||} ?E" by simp
    then show ?thesis by (simp only: gen_inst_refl)
  qed
  note T = Theorem_10[OF ty coll inv v\<tau> As\<tau>]
  show "\<exists>r. infer {||} ?E pq_Q (TVar 0) V r" by (rule T(1))
  show "\<exists>\<theta> V' \<mu>. r = Some (\<theta>, V') \<and> valid_subst \<mu> \<and>
      (\<forall>v \<in> (ftv_env ?E - fset {||}) \<union> ftv (TVar 0). vimg ?\<tau> v = tsubst \<mu> (vimg \<theta> v))"
    if "infer {||} ?E pq_Q (TVar 0) V r" using that by (rule T(2))
qed
end
