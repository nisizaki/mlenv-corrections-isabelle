theory No_Principal
  imports Infer_Examples
begin

section \<open>The type system has no principal typings, even for closed programs\<close>

text \<open>
  Formalization only (\<^verbatim>\<open>PRINCIPAL_TYPING.md\<close>, section 3.3; decided by the user,
  \<^verbatim>\<open>WORKLOG.md\<close> instruction 19).  The closed term
  \<open>Q' = \<lambda>e.\<lambda>e\<^sub>1.\<lambda>e\<^sub>2.\<lambda>a.\<lambda>z.(K \<circ> ((L'/z)\<cdot>id))\<close> (the constant \<open>np_Q\<close>), with
  \<open>L' = \<lambda>e.((a/u)\<cdot>e)\<close> (\<open>np_L\<close>) and \<open>K = (y \<circ> (z e\<^sub>1))(y \<circ> (z e\<^sub>2))\<close> (\<open>np_K\<close>), is typed from the
  empty context \<open>\<rho>\<^sub>0\<close> (\<open>PVar(\<rho>\<^sub>0) = \<emptyset>\<close>) with the expected type \<open>\<alpha>\<close>.  \<open>K \<circ> ((L'/z)\<cdot>id)\<close> is
  \<open>let z = L' in K\<close> (Section 3.4), and the \<open>\<lambda>\<close>'s put the bindings that rules Lam\<open>\<triangleright>\<close> and Extn\<open>\<triangleright>\<close>
  need.  \<open>Q'\<close> is a variant of the example \<open>Q\<close> of \<^verbatim>\<open>PRINCIPAL_TYPING.md\<close>: \<open>K\<close> is the one of \<open>Q\<close>,
  and \<open>L'\<close> is the function of the example \<open>P\<close> there, in place of the identity function
  \<open>\<lambda>e\<^sub>1.(id \<circ> e\<^sub>1)\<close> of \<open>Q\<close>.  With \<open>L'\<close>, the first call of infer on the let is a term without
  environment composition, for which Theorem 9 holds (\<open>complete_comp_free\<close>), and the proof that
  infer fails uses this.  The examples \<open>Q\<close> and \<open>P\<close> themselves, and those of sections 3.2 and 3.4
  there, are not formalized.  The following facts are shown.
  \<^item> \<open>Q'\<close> is \<open>\<triangleright>\<close>-typable: the closure of the let quantifies the general type variables of the
    bindings of the argument type of \<open>L'\<close>, so that the two uses of \<open>z\<close> can give the binding of
    \<open>y\<close> the types \<open>\<kappa>\<^sub>2 \<rightarrow> \<kappa>\<^sub>3\<close> and \<open>\<kappa>\<^sub>2\<close>.
  \<^item> There is no principal typing: in every typing the types of \<open>e\<^sub>1\<close> and \<open>e\<^sub>2\<close> are environment
    types with the same bound variables and the same tail, so no typing is more general than both
    a typing in which they do not bind \<open>w\<close> and a typing in which they bind \<open>w\<close> with different
    types.
  \<^item> Every run of infer fails: the first call is principal, so the type it gives \<open>z\<close> is
    \<open>{u : \<gamma>}\<rho> \<rightarrow> {u : \<delta>}\<rho>\<close> with an environment type variable \<open>\<rho>\<close>, which cannot be quantified, and
    both uses of \<open>z\<close> give \<open>y\<close> the same type.
  \<^item> Hence Theorems 9 and 10 fail for \<open>Q'\<close> and the empty context.
  Variables: \<open>e = 0\<close>, \<open>e\<^sub>1 = 1\<close>, \<open>e\<^sub>2 = 2\<close>, \<open>a = 3\<close>, \<open>z = 4\<close>, \<open>u = 5\<close>, \<open>y = 6\<close>, and \<open>w = 7\<close> for the second
  typing.
\<close>

definition np_L :: trm where "np_L = Lam 0 (Extn (Var 3) 5 (Var 0))"
definition np_K :: trm where
  "np_K = App (Comp (Var 6) (App (Var 4) (Var 1))) (Comp (Var 6) (App (Var 4) (Var 2)))"
definition np_body :: trm where "np_body = Comp np_K (Extn np_L 4 Id)"
definition np_Q :: trm where "np_Q = Lam 0 (Lam 1 (Lam 2 (Lam 3 (Lam 4 np_body))))"

lemma np_body_mlet: "np_body = mlet 4 np_L np_K"
  by (simp add: np_body_def mlet_def)

lemma comp_free_np_L: "comp_free (Extn np_L 4 Id)"
  by (simp add: np_L_def)

definition np_rho0 :: evar where "np_rho0 = EVar {||} 0"

subsection \<open>Typings\<close>

text \<open>Rule Lam\<open>\<triangleright>\<close> for a monomorphic context given as an environment type.\<close>

lemma sd_Lam_mono:
  assumes "smono_env (\<lbrace>x : A\<rbrace> E) \<triangleright> M : B" and "valid_ty C"
  shows "smono_env (\<lbrace>x : C\<rbrace> E) \<triangleright> Lam x M : A \<rightarrow> B"
proof -
  obtain m \<rho> where E: "E = Env m \<rho>" by (cases E)
  have "SE (fmupd x (smono A) (fmmap smono m)) \<rho> \<triangleright> M : B" using assms(1) by (simp add: E fmmap_fmupd)
  then have "SE (fmupd x (smono C) (fmmap smono m)) \<rho> \<triangleright> Lam x M : A \<rightarrow> B"
    by (rule sdtyping.Lam) (use assms(2) in simp)
  then show ?thesis by (simp add: E fmmap_fmupd)
qed

text \<open>A variable quantified by the closure of \<open>{x : T}H\<^sub>0\<close>: it occurs in \<open>T\<close>, in no other binding,
  and not in \<open>F\<close>.\<close>

lemma clos_vars_extI:
  assumes "Inl b \<in> ftv T" and "b \<notin> F" and "\<And>x' A. elookup H\<^sub>0 x' = Some A \<Longrightarrow> x' \<noteq> x \<Longrightarrow> Inl b \<notin> ftv A"
  shows "b \<in> clos_vars (\<lbrace>x : T\<rbrace> H\<^sub>0) F"
  unfolding clos_vars_def mem_Collect_eq
proof (intro conjI ex1I[of _ x])
  show "b \<notin> F" by (rule assms(2))
  show "\<exists>A. elookup (\<lbrace>x : T\<rbrace> H\<^sub>0) x = Some A \<and> Inl b \<in> ftv A" using assms(1) by simp
  fix x'
  assume "\<exists>A. elookup (\<lbrace>x : T\<rbrace> H\<^sub>0) x' = Some A \<and> Inl b \<in> ftv A"
  then obtain A where l: "elookup (\<lbrace>x : T\<rbrace> H\<^sub>0) x' = Some A" and bA: "Inl b \<in> ftv A" by blast
  show "x' = x"
  proof (rule ccontr)
    assume "x' \<noteq> x"
    with l have "elookup H\<^sub>0 x' = Some A" by simp
    with \<open>x' \<noteq> x\<close> bA assms(3) show False by blast
  qed
qed

lemma sd_Var_mono: "valid_env E \<Longrightarrow> elookup E x = Some T \<Longrightarrow> smono_env E \<triangleright> Var x : T"
  by (rule sdtyping_Var_sinst[where f = TVar]) simp_all

lemma sd_Id_mono: "valid_env E \<Longrightarrow> smono_env E \<triangleright> Id : TEnv E"
  using sdtyping.Id[of "smono_env E" TVar] by simp

definition np_rho1 :: evar where "np_rho1 = EVar {|0, 1, 2, 3, 4|} 1"

text \<open>The typing of the body \<open>K \<circ> ((L'/z)\<cdot>id)\<close> in the monomorphic context
  \<open>{e : \<beta>\<^sub>1\<^sub>0}{e\<^sub>1 : A\<^sub>1}{e\<^sub>2 : A\<^sub>2}{a : \<beta>\<^sub>1\<^sub>3}{z : \<beta>\<^sub>1\<^sub>4}\<rho>\<^sub>1\<close> (type variables are numbers).  \<open>L'\<close> gets the type
  \<open>T\<^sub>a\<^sub>r\<^sub>g \<rightarrow> T\<^sub>r\<^sub>e\<^sub>s\<close> with \<open>T\<^sub>a\<^sub>r\<^sub>g = {u : \<beta>\<^sub>3\<^sub>0}{y : \<beta>\<^sub>3\<^sub>1}R\<close> and \<open>T\<^sub>r\<^sub>e\<^sub>s = {u : \<beta>\<^sub>1\<^sub>3}{y : \<beta>\<^sub>3\<^sub>1}R\<close>, the closure of the
  let quantifies (at least) the variables \<open>Qs\<close> of \<open>T\<^sub>a\<^sub>r\<^sub>g\<close>, and the types \<open>A\<^sub>1\<close>, \<open>A\<^sub>2\<close> of \<open>e\<^sub>1\<close>, \<open>e\<^sub>2\<close> are
  the instances of \<open>T\<^sub>a\<^sub>r\<^sub>g\<close> by \<open>f\<^sub>1\<close>, \<open>f\<^sub>2\<close>, which give \<open>y\<close> the types \<open>\<beta>\<^sub>2\<^sub>1 \<rightarrow> \<beta>\<^sub>2\<^sub>2\<close> and \<open>\<beta>\<^sub>2\<^sub>1\<close>.\<close>

lemma np_body_typing:
  fixes R :: envty and Qs :: "tvar fset" and f1 f2 :: "tvar \<Rightarrow> ty"
  defines "Targ \<equiv> TEnv (\<lbrace>5 : TVar 30\<rbrace> \<lbrace>6 : TVar 31\<rbrace> R)"
    and "Tres \<equiv> TEnv (\<lbrace>5 : TVar 13\<rbrace> \<lbrace>6 : TVar 31\<rbrace> R)"
  defines "A1 \<equiv> tsubst (qsubst (fset Qs) f1) Targ" and "A2 \<equiv> tsubst (qsubst (fset Qs) f2) Targ"
  assumes vT: "valid_ty Targ" and R5: "5 |\<notin>| edom R" and R6: "6 |\<notin>| edom R"
    and vf1: "\<forall>i. valid_ty (f1 i)" and vf2: "\<forall>i. valid_ty (f2 i)"
    and f1: "f1 31 = TVar 21 \<rightarrow> TVar 22" and f2: "f2 31 = TVar 21"
    and Q31: "31 |\<in>| Qs" and QT: "\<forall>b \<in> fset Qs. Inl b \<in> ftv Targ"
    and Qf: "\<forall>b \<in> fset Qs. Inl b \<notin> ftv A1 \<and> Inl b \<notin> ftv A2 \<and> b \<noteq> 10 \<and> b \<noteq> 13 \<and> b \<noteq> 14"
  shows "smono_env (\<lbrace>4 : TVar 14\<rbrace> \<lbrace>3 : TVar 13\<rbrace> \<lbrace>2 : A2\<rbrace> \<lbrace>1 : A1\<rbrace> \<lbrace>0 : TVar 10\<rbrace> Env fmempty np_rho1) \<triangleright>
      np_body : TVar 22"
proof -
  define H0 where "H0 = \<lbrace>3 : TVar 13\<rbrace> \<lbrace>2 : A2\<rbrace> \<lbrace>1 : A1\<rbrace> \<lbrace>0 : TVar 10\<rbrace> Env fmempty np_rho1"
  define H where "H = \<lbrace>4 : Targ \<rightarrow> Tres\<rbrace> H0"
  have vq1: "valid_subst (qsubst (fset Qs) f1)" using vf1 by (intro valid_qsubst) simp_all
  have vq2: "valid_subst (qsubst (fset Qs) f2)" using vf2 by (intro valid_qsubst) simp_all
  have vA1: "valid_ty A1" unfolding A1_def using vq1 vT by (rule valid_tsubst)
  have vA2: "valid_ty A2" unfolding A2_def using vq2 vT by (rule valid_tsubst)
  have vTres: "valid_ty Tres" using vT R5 R6 by (simp add: Targ_def Tres_def valid_env_ext)
  have vH0: "valid_env H0" using vA1 vA2 by (simp add: H0_def np_rho1_def valid_env_ext)
  have vE1: "valid_env (\<lbrace>4 : TVar 14\<rbrace> H0)" using vH0 by (simp add: H0_def np_rho1_def valid_env_ext)
  have vH: "valid_env H" using vH0 vT vTres by (simp add: H_def H0_def np_rho1_def valid_env_ext)
  \<comment> \<open>1. The function \<open>L'\<close>.\<close>
  have tL: "smono_env (\<lbrace>4 : TVar 14\<rbrace> H0) \<triangleright> np_L : Targ \<rightarrow> Tres"
  proof -
    define Eb where "Eb = \<lbrace>4 : TVar 14\<rbrace> \<lbrace>3 : TVar 13\<rbrace> \<lbrace>2 : A2\<rbrace> \<lbrace>1 : A1\<rbrace> Env fmempty np_rho1"
    have eq: "\<lbrace>4 : TVar 14\<rbrace> H0 = \<lbrace>0 : TVar 10\<rbrace> Eb" by (rule env_eqI) (simp_all add: H0_def Eb_def)
    have vEb: "valid_env (\<lbrace>0 : Targ\<rbrace> Eb)" using vT vA1 vA2 by (simp add: Eb_def np_rho1_def valid_env_ext)
    have t3: "smono_env (\<lbrace>0 : Targ\<rbrace> Eb) \<triangleright> Var 3 : TVar 13" using vEb by (rule sd_Var_mono) (simp add: Eb_def)
    have t0: "smono_env (\<lbrace>0 : Targ\<rbrace> Eb) \<triangleright> Var 0 : TEnv (\<lbrace>5 : TVar 30\<rbrace> \<lbrace>6 : TVar 31\<rbrace> R)"
      using vEb by (rule sd_Var_mono) (simp add: Targ_def)
    have "smono_env (\<lbrace>0 : Targ\<rbrace> Eb) \<triangleright> Extn (Var 3) 5 (Var 0) : Tres"
      unfolding Tres_def by (rule sd_Extn'[OF t3 t0 refl]) (use R5 in simp_all)
    then have "smono_env (\<lbrace>0 : TVar 10\<rbrace> Eb) \<triangleright> Lam 0 (Extn (Var 3) 5 (Var 0)) : Targ \<rightarrow> Tres"
      by (rule sd_Lam_mono) simp
    then show ?thesis by (simp only: eq np_L_def)
  qed
  \<comment> \<open>2. The environment \<open>(L'/z)\<cdot>id\<close>.\<close>
  have tId: "smono_env (\<lbrace>4 : TVar 14\<rbrace> H0) \<triangleright> Id : TEnv (\<lbrace>4 : TVar 14\<rbrace> H0)" using vE1 by (rule sd_Id_mono)
  have H04: "4 |\<notin>| edom H0" by (simp add: H0_def)
  have tN: "smono_env (\<lbrace>4 : TVar 14\<rbrace> H0) \<triangleright> Extn np_L 4 Id : TEnv H"
    unfolding H_def by (rule sd_Extn'[OF tL tId refl H04 refl])
  \<comment> \<open>3. The closure of the let quantifies at least the variables \<open>Qs\<close>.\<close>
  let ?F = "Ftv_env (smono_env (\<lbrace>4 : TVar 14\<rbrace> H0))"
  have FE: "?F = {\<alpha>. Inl \<alpha> \<in> ftv_env (\<lbrace>4 : TVar 14\<rbrace> H0)}" by (rule Ftv_env_smono)
  have ftvE1: "ftv_env (\<lbrace>4 : TVar 14\<rbrace> H0) = {Inl 14, Inl 13, Inl 10, Inr np_rho1} \<union> ftv A2 \<union> ftv A1"
    by (simp add: H0_def ftv_env_ext) blast
  have Qcl: "fset Qs \<subseteq> clos_vars H ?F"
  proof
    fix b
    assume bQ: "b \<in> fset Qs"
    have bT: "Inl b \<in> ftv (Targ \<rightarrow> Tres)" using QT bQ by simp
    have bF: "b \<notin> ?F" using Qf bQ by (simp add: FE ftvE1)
    have other: "Inl b \<notin> ftv A" if "elookup H0 x' = Some A" and "x' \<noteq> 4" for x' A
    proof -
      have "A = TVar 13 \<or> A = A2 \<or> A = A1 \<or> A = TVar 10"
        using that(1) by (simp add: H0_def split: if_splits)
      moreover have "Inl b \<notin> ftv A1" "Inl b \<notin> ftv A2" "b \<noteq> 10" "b \<noteq> 13" using Qf bQ by simp_all
      ultimately show ?thesis by auto
    qed
    show "b \<in> clos_vars H ?F" unfolding H_def using bT bF other by (rule clos_vars_extI)
  qed
  have cl_le: "closure H ?F \<preceq>\<^sub>e sforall_set Qs H"
  proof -
    have "fset Qs \<subseteq> fset (Abs_fset (clos_vars H ?F))" using Qcl by (simp add: Abs_fset_inverse)
    then have "sforall_set (Abs_fset (clos_vars H ?F)) H \<preceq>\<^sub>e sforall_set Qs H" by (rule sforall_set_mono)
    then show ?thesis by (simp only: closure_sforall_set)
  qed
  \<comment> \<open>4. The two uses of \<open>z\<close>.\<close>
  let ?eps = "sforall_set Qs H"
  have veps: "valid_senv ?eps" using vH by simp
  have R56: "5 |\<in>| pvar (erow R)" "6 |\<in>| pvar (erow R)"
    using vT R5 R6 by (simp_all add: Targ_def valid_env_ext)
  have use_z: "?eps \<triangleright> Comp (Var 6) (App (Var 4) (Var x)) : f 31"
    if vf: "\<forall>i. valid_ty (f i)" and Ax: "tsubst (qsubst (fset Qs) f) Targ = Ax" and lx: "elookup H x = Some Ax"
      and x4: "x \<noteq> 4" and QA: "\<forall>b \<in> fset Qs. Inl b \<notin> ftv Ax" for f x Ax
  proof -
    have vq: "valid_subst (qsubst (fset Qs) f)" using vf by (intro valid_qsubst) simp_all
    have sE: "sinst_env f ?eps = esubst (qsubst (fset Qs) f) H" by (rule sinst_env_sforall_set)
    have l4: "elookup (esubst (qsubst (fset Qs) f) H) 4 =
        Some (tsubst (qsubst (fset Qs) f) Targ \<rightarrow> tsubst (qsubst (fset Qs) f) Tres)"
      using elookup_esubst_valid[OF vq vH, of 4 "Targ \<rightarrow> Tres"] by (simp add: H_def)
    have t4: "?eps \<triangleright> Var 4 : Ax \<rightarrow> tsubst (qsubst (fset Qs) f) Tres"
      by (rule sdtyping_Var_sinst[OF veps vf]) (simp only: sE l4 Ax)
    have lxq: "elookup (esubst (qsubst (fset Qs) f) H) x = Some (tsubst (qsubst (fset Qs) f) Ax)"
      using vq vH lx by (rule elookup_esubst_valid)
    have fx: "tsubst (qsubst (fset Qs) f) Ax = Ax"
      using QA by (intro tsubst_qsubst_idle) blast
    have tx: "?eps \<triangleright> Var x : Ax" by (rule sdtyping_Var_sinst[OF veps vf]) (simp only: sE lxq fx)
    define H1 where "H1 = esubst (qsubst (fset Qs) f) (\<lbrace>5 : TVar 13\<rbrace> \<lbrace>6 : TVar 31\<rbrace> R)"
    have Tres1: "tsubst (qsubst (fset Qs) f) Tres = TEnv H1" by (simp add: Tres_def H1_def)
    have tapp: "?eps \<triangleright> App (Var 4) (Var x) : TEnv H1" using t4 tx by (simp only: Tres1) (rule sdtyping.App)
    \<comment> \<open>The closure of the type of \<open>z x\<close> quantifies nothing: its variables are in the context.\<close>
    define E' where "E' = esubst (qsubst (fset Qs) f) (\<lbrace>6 : TVar 31\<rbrace> R)"
    have q13: "tsubst (qsubst (fset Qs) f) (TVar 13) = TVar 13" using Qf by (intro tsubst_qsubst_idle) auto
    have pv: "5 |\<in>| pvar (erow (\<lbrace>6 : TVar 31\<rbrace> R))" using R56 by simp
    have H1e: "H1 = \<lbrace>5 : TVar 13\<rbrace> E'" unfolding H1_def E'_def using esubst_ext[OF vq pv] q13 by simp
    have Axe: "Ax = TEnv (\<lbrace>5 : tsubst (qsubst (fset Qs) f) (TVar 30)\<rbrace> E')"
      unfolding Ax[symmetric] Targ_def E'_def using esubst_ext[OF vq pv] by simp
    have E'5: "5 |\<notin>| edom E'" using R5 by (simp add: E'_def edom_esubst qsubst_def)
    have ftvH1: "ftv_env H1 \<subseteq> insert (Inl 13) (ftv Ax)"
      using E'5 by (simp add: H1e Axe ftv_env_ext) blast
    have Ax_H: "ftv Ax \<subseteq> ftv_env H" using lx by (rule ftv_elookup_subset)
    have i13: "Inl 13 \<in> ftv_env H" using ftv_elookup_subset[of H 3 "TVar 13"] by (simp add: H_def H0_def)
    have cl0: "clos_vars H1 (Ftv_env ?eps) = {}"
    proof (rule equals0I)
      fix b
      assume b: "b \<in> clos_vars H1 (Ftv_env ?eps)"
      then have bH1: "Inl b \<in> ftv_env H1" by (rule clos_vars_Ftv)
      have bF: "b \<notin> Ftv_env ?eps" using b by (simp add: clos_vars_def)
      from bH1 ftvH1 have "b = 13 \<or> Inl b \<in> ftv Ax" by blast
      then show False
      proof
        assume "b = 13"
        with i13 Qf bF show False by (auto simp: Ftv_sforall_set)
      next
        assume "Inl b \<in> ftv Ax"
        with Ax_H QA bF show False by (auto simp: Ftv_sforall_set)
      qed
    qed
    have cl: "closure H1 (Ftv_env ?eps) = smono_env H1"
      by (simp only: closure_sforall_set cl0 Abs_fset_empty sforall_set_empty)
    have vH1: "valid_env H1" using tapp by (auto dest: sdtyping_valid)
    have l6: "elookup H1 6 = Some (f 31)"
    proof -
      have v56: "valid_env (\<lbrace>5 : TVar 13\<rbrace> \<lbrace>6 : TVar 31\<rbrace> R)" using vTres by (simp add: Tres_def)
      have "elookup H1 6 = Some (tsubst (qsubst (fset Qs) f) (TVar 31))"
        unfolding H1_def using vq v56 by (rule elookup_esubst_valid) simp
      then show ?thesis using Q31 by (simp add: qsubst_def)
    qed
    have "closure H1 (Ftv_env ?eps) \<triangleright> Var 6 : f 31" unfolding cl using vH1 l6 by (rule sd_Var_mono)
    with tapp show ?thesis by (rule sdtyping.Comp)
  qed
  have l1: "elookup H 1 = Some A1" by (simp add: H_def H0_def)
  have l2: "elookup H 2 = Some A2" by (simp add: H_def H0_def)
  have a1: "tsubst (qsubst (fset Qs) f1) Targ = A1" by (simp add: A1_def)
  have a2: "tsubst (qsubst (fset Qs) f2) Targ = A2" by (simp add: A2_def)
  have u1: "?eps \<triangleright> Comp (Var 6) (App (Var 4) (Var 1)) : TVar 21 \<rightarrow> TVar 22"
    using use_z[OF vf1 a1 l1] Qf f1 by auto
  have u2: "?eps \<triangleright> Comp (Var 6) (App (Var 4) (Var 2)) : TVar 21"
    using use_z[OF vf2 a2 l2] Qf f2 by auto
  have tK: "?eps \<triangleright> np_K : TVar 22" unfolding np_K_def using u1 u2 by (rule sdtyping.App)
  \<comment> \<open>5. The let.\<close>
  have "closure H ?F \<triangleright> np_K : TVar 22" using tK cl_le by (rule Lemma_3)
  with tN have "smono_env (\<lbrace>4 : TVar 14\<rbrace> H0) \<triangleright> Comp np_K (Extn np_L 4 Id) : TVar 22"
    by (rule sdtyping.Comp)
  then show ?thesis by (simp only: np_body_def H0_def)
qed

text \<open>The typing of \<open>Q'\<close> from the monomorphic context \<open>E\<^sub>0\<close> that binds the five \<open>\<lambda>\<close>-variables.\<close>

lemma np_Q_typing:
  fixes R :: envty and Qs :: "tvar fset" and f1 f2 :: "tvar \<Rightarrow> ty"
  defines "Targ \<equiv> TEnv (\<lbrace>5 : TVar 30\<rbrace> \<lbrace>6 : TVar 31\<rbrace> R)"
  defines "A1 \<equiv> tsubst (qsubst (fset Qs) f1) Targ" and "A2 \<equiv> tsubst (qsubst (fset Qs) f2) Targ"
  defines "E0 \<equiv> \<lbrace>0 : TVar 90\<rbrace> \<lbrace>1 : TVar 90\<rbrace> \<lbrace>2 : TVar 90\<rbrace> \<lbrace>3 : TVar 90\<rbrace> \<lbrace>4 : TVar 90\<rbrace> Env fmempty np_rho1"
  assumes vT: "valid_ty Targ" and R5: "5 |\<notin>| edom R" and R6: "6 |\<notin>| edom R"
    and vf1: "\<forall>i. valid_ty (f1 i)" and vf2: "\<forall>i. valid_ty (f2 i)"
    and f1: "f1 31 = TVar 21 \<rightarrow> TVar 22" and f2: "f2 31 = TVar 21"
    and Q31: "31 |\<in>| Qs" and QT: "\<forall>b \<in> fset Qs. Inl b \<in> ftv Targ"
    and Qf: "\<forall>b \<in> fset Qs. Inl b \<notin> ftv A1 \<and> Inl b \<notin> ftv A2 \<and> b \<noteq> 10 \<and> b \<noteq> 13 \<and> b \<noteq> 14"
  shows "smono_env E0 \<triangleright> np_Q : TVar 10 \<rightarrow> A1 \<rightarrow> A2 \<rightarrow> TVar 13 \<rightarrow> TVar 14 \<rightarrow> TVar 22"
proof -
  have tb: "smono_env (\<lbrace>4 : TVar 14\<rbrace> \<lbrace>3 : TVar 13\<rbrace> \<lbrace>2 : A2\<rbrace> \<lbrace>1 : A1\<rbrace> \<lbrace>0 : TVar 10\<rbrace> Env fmempty np_rho1) \<triangleright>
      np_body : TVar 22"
    unfolding A1_def A2_def Targ_def
    by (rule np_body_typing) (use vT R5 R6 vf1 vf2 f1 f2 Q31 QT Qf in \<open>simp_all add: Targ_def A1_def A2_def\<close>)
  have v: "valid_ty (TVar 90)" by simp
  have t4: "smono_env (\<lbrace>4 : TVar 90\<rbrace> \<lbrace>3 : TVar 13\<rbrace> \<lbrace>2 : A2\<rbrace> \<lbrace>1 : A1\<rbrace> \<lbrace>0 : TVar 10\<rbrace> Env fmempty np_rho1) \<triangleright>
      Lam 4 np_body : TVar 14 \<rightarrow> TVar 22"
    using tb v by (rule sd_Lam_mono)
  have e3: "\<lbrace>4 : TVar 90\<rbrace> \<lbrace>3 : TVar 13\<rbrace> \<lbrace>2 : A2\<rbrace> \<lbrace>1 : A1\<rbrace> \<lbrace>0 : TVar 10\<rbrace> Env fmempty np_rho1 =
      \<lbrace>3 : TVar 13\<rbrace> \<lbrace>4 : TVar 90\<rbrace> \<lbrace>2 : A2\<rbrace> \<lbrace>1 : A1\<rbrace> \<lbrace>0 : TVar 10\<rbrace> Env fmempty np_rho1"
    by (rule env_eqI) simp_all
  have t3: "smono_env (\<lbrace>3 : TVar 90\<rbrace> \<lbrace>4 : TVar 90\<rbrace> \<lbrace>2 : A2\<rbrace> \<lbrace>1 : A1\<rbrace> \<lbrace>0 : TVar 10\<rbrace> Env fmempty np_rho1) \<triangleright>
      Lam 3 (Lam 4 np_body) : TVar 13 \<rightarrow> TVar 14 \<rightarrow> TVar 22"
    using t4[unfolded e3] v by (rule sd_Lam_mono)
  have e2: "\<lbrace>3 : TVar 90\<rbrace> \<lbrace>4 : TVar 90\<rbrace> \<lbrace>2 : A2\<rbrace> \<lbrace>1 : A1\<rbrace> \<lbrace>0 : TVar 10\<rbrace> Env fmempty np_rho1 =
      \<lbrace>2 : A2\<rbrace> \<lbrace>3 : TVar 90\<rbrace> \<lbrace>4 : TVar 90\<rbrace> \<lbrace>1 : A1\<rbrace> \<lbrace>0 : TVar 10\<rbrace> Env fmempty np_rho1"
    by (rule env_eqI) simp_all
  have t2: "smono_env (\<lbrace>2 : TVar 90\<rbrace> \<lbrace>3 : TVar 90\<rbrace> \<lbrace>4 : TVar 90\<rbrace> \<lbrace>1 : A1\<rbrace> \<lbrace>0 : TVar 10\<rbrace> Env fmempty np_rho1) \<triangleright>
      Lam 2 (Lam 3 (Lam 4 np_body)) : A2 \<rightarrow> TVar 13 \<rightarrow> TVar 14 \<rightarrow> TVar 22"
    using t3[unfolded e2] v by (rule sd_Lam_mono)
  have e1: "\<lbrace>2 : TVar 90\<rbrace> \<lbrace>3 : TVar 90\<rbrace> \<lbrace>4 : TVar 90\<rbrace> \<lbrace>1 : A1\<rbrace> \<lbrace>0 : TVar 10\<rbrace> Env fmempty np_rho1 =
      \<lbrace>1 : A1\<rbrace> \<lbrace>2 : TVar 90\<rbrace> \<lbrace>3 : TVar 90\<rbrace> \<lbrace>4 : TVar 90\<rbrace> \<lbrace>0 : TVar 10\<rbrace> Env fmempty np_rho1"
    by (rule env_eqI) simp_all
  have t1: "smono_env (\<lbrace>1 : TVar 90\<rbrace> \<lbrace>2 : TVar 90\<rbrace> \<lbrace>3 : TVar 90\<rbrace> \<lbrace>4 : TVar 90\<rbrace> \<lbrace>0 : TVar 10\<rbrace> Env fmempty np_rho1) \<triangleright>
      Lam 1 (Lam 2 (Lam 3 (Lam 4 np_body))) : A1 \<rightarrow> A2 \<rightarrow> TVar 13 \<rightarrow> TVar 14 \<rightarrow> TVar 22"
    using t2[unfolded e1] v by (rule sd_Lam_mono)
  have e0: "\<lbrace>1 : TVar 90\<rbrace> \<lbrace>2 : TVar 90\<rbrace> \<lbrace>3 : TVar 90\<rbrace> \<lbrace>4 : TVar 90\<rbrace> \<lbrace>0 : TVar 10\<rbrace> Env fmempty np_rho1 =
      \<lbrace>0 : TVar 10\<rbrace> \<lbrace>1 : TVar 90\<rbrace> \<lbrace>2 : TVar 90\<rbrace> \<lbrace>3 : TVar 90\<rbrace> \<lbrace>4 : TVar 90\<rbrace> Env fmempty np_rho1"
    by (rule env_eqI) simp_all
  have "smono_env (\<lbrace>0 : TVar 90\<rbrace> \<lbrace>1 : TVar 90\<rbrace> \<lbrace>2 : TVar 90\<rbrace> \<lbrace>3 : TVar 90\<rbrace> \<lbrace>4 : TVar 90\<rbrace> Env fmempty np_rho1) \<triangleright>
      Lam 0 (Lam 1 (Lam 2 (Lam 3 (Lam 4 np_body)))) : TVar 10 \<rightarrow> A1 \<rightarrow> A2 \<rightarrow> TVar 13 \<rightarrow> TVar 14 \<rightarrow> TVar 22"
    using t1[unfolded e0] v by (rule sd_Lam_mono)
  then show ?thesis by (simp only: E0_def np_Q_def)
qed

text \<open>Two typings.  In both, \<open>e\<^sub>1\<close> and \<open>e\<^sub>2\<close> get environment types with the tail \<open>\<rho>\<^sub>R\<close>; in the
  second they also bind \<open>w\<close>, with different types.\<close>

definition np_rhoR :: evar where "np_rhoR = EVar {|5, 6, 7|} 2"
definition np_f :: "ty \<Rightarrow> ty \<Rightarrow> ty \<Rightarrow> tvar \<Rightarrow> ty" where
  "np_f a b c i = (if i = 30 then a else if i = 31 then b else if i = 32 then c else TVar i)"
definition np_E0 :: envty where
  "np_E0 = \<lbrace>0 : TVar 90\<rbrace> \<lbrace>1 : TVar 90\<rbrace> \<lbrace>2 : TVar 90\<rbrace> \<lbrace>3 : TVar 90\<rbrace> \<lbrace>4 : TVar 90\<rbrace> Env fmempty np_rho1"
definition np_A1 :: ty where "np_A1 = TEnv (\<lbrace>5 : TVar 11\<rbrace> \<lbrace>6 : TVar 21 \<rightarrow> TVar 22\<rbrace> Env fmempty np_rhoR)"
definition np_A2 :: ty where "np_A2 = TEnv (\<lbrace>5 : TVar 12\<rbrace> \<lbrace>6 : TVar 21\<rbrace> Env fmempty np_rhoR)"
definition np_B1 :: ty where
  "np_B1 = TEnv (\<lbrace>5 : TVar 11\<rbrace> \<lbrace>6 : TVar 21 \<rightarrow> TVar 22\<rbrace> \<lbrace>7 : TVar 23\<rbrace> Env fmempty np_rhoR)"
definition np_B2 :: ty where
  "np_B2 = TEnv (\<lbrace>5 : TVar 12\<rbrace> \<lbrace>6 : TVar 21\<rbrace> \<lbrace>7 : TVar 24\<rbrace> Env fmempty np_rhoR)"

text \<open>The substitution of a typing of \<open>Q'\<close>: \<open>\<rho>\<^sub>0 := E\<close> and \<open>\<alpha> := T\<close>.\<close>

definition np_sub :: "ty \<Rightarrow> envty \<Rightarrow> subst" where
  "np_sub T E = ((fst id_subst)(0 := T), (snd id_subst)(np_rho0 := E))"

lemma np_sub_props:
  assumes "valid_ty T" and "valid_env E"
  shows "valid_subst (np_sub T E)"
    and "ssubst_env (np_sub T E) (sforall_set {||} (Env fmempty np_rho0)) = smono_env E"
    and "tsubst (np_sub T E) (TVar 0) = T"
proof -
  have "valid_subst ((fst id_subst)(0 := T), snd id_subst)"
    by (rule valid_subst_fst[OF valid_id_subst, where S = "{0}"]) (use assms(1) in auto)
  then show "valid_subst (np_sub T E)" unfolding np_sub_def
    using valid_subst_snd_upd[of "((fst id_subst)(0 := T), snd id_subst)" E np_rho0] assms(2)
    by (simp add: np_rho0_def)
  show "ssubst_env (np_sub T E) (sforall_set {||} (Env fmempty np_rho0)) = smono_env E"
    by (simp only: ssubst_sforall_empty_var) (simp add: np_sub_def)
  show "tsubst (np_sub T E) (TVar 0) = T" by (simp add: np_sub_def id_subst_def)
qed

lemma valid_np_E0: "valid_env np_E0" by (simp add: np_E0_def np_rho1_def)

lemma np_typing_A:
  defines "TA \<equiv> TVar 10 \<rightarrow> np_A1 \<rightarrow> np_A2 \<rightarrow> TVar 13 \<rightarrow> TVar 14 \<rightarrow> TVar 22"
  shows "valid_subst (np_sub TA np_E0)"
    and "ssubst_env (np_sub TA np_E0) (sforall_set {||} (Env fmempty np_rho0)) \<triangleright> np_Q :
      tsubst (np_sub TA np_E0) (TVar 0)"
proof -
  let ?R = "Env fmempty np_rhoR" and ?Qs = "{|30, 31|} :: tvar fset"
  let ?f1 = "np_f (TVar 11) (TVar 21 \<rightarrow> TVar 22) (TVar 32)" and ?f2 = "np_f (TVar 12) (TVar 21) (TVar 32)"
  let ?Targ = "TEnv (\<lbrace>5 : TVar 30\<rbrace> \<lbrace>6 : TVar 31\<rbrace> ?R)"
  have a1: "tsubst (qsubst (fset ?Qs) ?f1) ?Targ = np_A1"
    by (simp add: np_A1_def qsubst_def np_f_def np_rhoR_def id_subst_def fmmap_fmupd)
  have a2: "tsubst (qsubst (fset ?Qs) ?f2) ?Targ = np_A2"
    by (simp add: np_A2_def qsubst_def np_f_def np_rhoR_def id_subst_def fmmap_fmupd)
  have vT: "valid_ty ?Targ" by (simp add: np_rhoR_def)
  have "smono_env np_E0 \<triangleright> np_Q : TVar 10 \<rightarrow> tsubst (qsubst (fset ?Qs) ?f1) ?Targ \<rightarrow>
      tsubst (qsubst (fset ?Qs) ?f2) ?Targ \<rightarrow> TVar 13 \<rightarrow> TVar 14 \<rightarrow> TVar 22"
    unfolding np_E0_def
    by (rule np_Q_typing[of ?R]) (simp_all add: a1 a2 np_A1_def np_A2_def np_f_def np_rhoR_def qsubst_def)
  then have tQ: "smono_env np_E0 \<triangleright> np_Q : TA" by (simp only: a1 a2 TA_def)
  have vTA: "valid_ty TA" by (simp add: TA_def np_A1_def np_A2_def np_rhoR_def)
  show "valid_subst (np_sub TA np_E0)" using vTA valid_np_E0 by (rule np_sub_props(1))
  show "ssubst_env (np_sub TA np_E0) (sforall_set {||} (Env fmempty np_rho0)) \<triangleright> np_Q :
      tsubst (np_sub TA np_E0) (TVar 0)"
    using tQ by (simp only: np_sub_props(2,3)[OF vTA valid_np_E0])
qed

lemma np_typing_B:
  defines "TB \<equiv> TVar 10 \<rightarrow> np_B1 \<rightarrow> np_B2 \<rightarrow> TVar 13 \<rightarrow> TVar 14 \<rightarrow> TVar 22"
  shows "valid_subst (np_sub TB np_E0)"
    and "ssubst_env (np_sub TB np_E0) (sforall_set {||} (Env fmempty np_rho0)) \<triangleright> np_Q :
      tsubst (np_sub TB np_E0) (TVar 0)"
proof -
  let ?R = "\<lbrace>7 : TVar 32\<rbrace> Env fmempty np_rhoR" and ?Qs = "{|30, 31, 32|} :: tvar fset"
  let ?f1 = "np_f (TVar 11) (TVar 21 \<rightarrow> TVar 22) (TVar 23)" and ?f2 = "np_f (TVar 12) (TVar 21) (TVar 24)"
  let ?Targ = "TEnv (\<lbrace>5 : TVar 30\<rbrace> \<lbrace>6 : TVar 31\<rbrace> ?R)"
  have a1: "tsubst (qsubst (fset ?Qs) ?f1) ?Targ = np_B1"
    by (simp add: np_B1_def qsubst_def np_f_def np_rhoR_def id_subst_def fmmap_fmupd)
  have a2: "tsubst (qsubst (fset ?Qs) ?f2) ?Targ = np_B2"
    by (simp add: np_B2_def qsubst_def np_f_def np_rhoR_def id_subst_def fmmap_fmupd)
  have "smono_env np_E0 \<triangleright> np_Q : TVar 10 \<rightarrow> tsubst (qsubst (fset ?Qs) ?f1) ?Targ \<rightarrow>
      tsubst (qsubst (fset ?Qs) ?f2) ?Targ \<rightarrow> TVar 13 \<rightarrow> TVar 14 \<rightarrow> TVar 22"
    unfolding np_E0_def
    by (rule np_Q_typing[of ?R]) (simp_all add: a1 a2 np_B1_def np_B2_def np_f_def np_rhoR_def qsubst_def)
  then have tQ: "smono_env np_E0 \<triangleright> np_Q : TB" by (simp only: a1 a2 TB_def)
  have vTB: "valid_ty TB" by (simp add: TB_def np_B1_def np_B2_def np_rhoR_def)
  show "valid_subst (np_sub TB np_E0)" using vTB valid_np_E0 by (rule np_sub_props(1))
  show "ssubst_env (np_sub TB np_E0) (sforall_set {||} (Env fmempty np_rho0)) \<triangleright> np_Q :
      tsubst (np_sub TB np_E0) (TVar 0)"
    using tQ by (simp only: np_sub_props(2,3)[OF vTB valid_np_E0])
qed

subsection \<open>No principal typing\<close>

lemma sd_Lam_monoE:
  assumes "smono_env E \<triangleright> Lam x M : T"
  obtains A B where "T = A \<rightarrow> B" and "smono_env (\<lbrace>x : A\<rbrace> E) \<triangleright> M : B"
proof -
  obtain m \<rho> where E: "E = Env m \<rho>" by (cases E)
  have "SE (fmmap smono m) \<rho> \<triangleright> Lam x M : T" using assms by (simp add: E)
  then obtain A B m' c where m: "fmmap smono m = fmupd x c m'" and T: "T = A \<rightarrow> B"
    and b: "SE (fmupd x (smono A) m') \<rho> \<triangleright> M : B"
    by (auto elim: sdtyping_LamE)
  have "fmupd x (smono A) m' = fmupd x (smono A) (fmmap smono m)" using m by simp
  then have "smono_env (\<lbrace>x : A\<rbrace> E) = SE (fmupd x (smono A) m') \<rho>" by (simp add: E fmmap_fmupd)
  with b T that show ?thesis by simp
qed

lemma sd_Var_monoE:
  assumes "smono_env E \<triangleright> Var x : T"
  shows "elookup E x = Some T"
proof (cases E)
  case (Env m \<rho>)
  have "SE (fmmap smono m) \<rho> \<triangleright> Var x : T" using assms by (simp add: Env)
  then obtain \<sigma> f where l: "fmlookup (fmmap smono m) x = Some \<sigma>" and T: "T = sinst f \<sigma>"
    by (auto elim: sdtyping_SE_VarE)
  from l obtain A where "fmlookup m x = Some A" and "\<sigma> = smono A" by auto
  with T show ?thesis by (simp add: Env)
qed

lemma elookup_esubst_notin:
  assumes "x |\<notin>| edom E"
  shows "elookup (esubst \<theta> E) x = elookup (snd \<theta> (erow E)) x"
proof -
  have n: "elookup E x = None" using assms by (simp add: elookup_None_iff)
  show ?thesis
  proof (cases "x |\<in>| edom (snd \<theta> (erow E))")
    case True
    then show ?thesis by (simp add: elookup_esubst)
  next
    case False
    then have "elookup (snd \<theta> (erow E)) x = None" by (simp add: elookup_None_iff)
    with False n show ?thesis by (simp add: elookup_esubst)
  qed
qed

text \<open>In every typing of \<open>Q'\<close>, the types of \<open>e\<^sub>1\<close> and \<open>e\<^sub>2\<close> are environment types with the same bound
  variables and the same tail: both are instances of the argument type of \<open>z\<close> by the closure of
  the let, which substitutes general type variables only.\<close>

lemma np_shape:
  assumes ty: "ssubst_env \<theta> (sforall_set {||} (Env fmempty np_rho0)) \<triangleright> np_Q : tsubst \<theta> (TVar 0)"
  obtains A0 E1 E2 A3 A4 B where "tsubst \<theta> (TVar 0) = A0 \<rightarrow> TEnv E1 \<rightarrow> TEnv E2 \<rightarrow> A3 \<rightarrow> A4 \<rightarrow> B"
    and "edom E1 = edom E2" and "erow E1 = erow E2"
proof -
  define E0 where "E0 = snd \<theta> np_rho0"
  have t: "smono_env E0 \<triangleright> np_Q : tsubst \<theta> (TVar 0)" using ty by (simp only: ssubst_sforall_empty_var E0_def)
  obtain A0 T0 where e0: "tsubst \<theta> (TVar 0) = A0 \<rightarrow> T0"
    and t0: "smono_env (\<lbrace>0 : A0\<rbrace> E0) \<triangleright> Lam 1 (Lam 2 (Lam 3 (Lam 4 np_body))) : T0"
    using t unfolding np_Q_def by (rule sd_Lam_monoE)
  obtain A1 T1 where e1: "T0 = A1 \<rightarrow> T1"
    and t1: "smono_env (\<lbrace>1 : A1\<rbrace> \<lbrace>0 : A0\<rbrace> E0) \<triangleright> Lam 2 (Lam 3 (Lam 4 np_body)) : T1"
    using t0 by (rule sd_Lam_monoE)
  obtain A2 T2 where e2: "T1 = A2 \<rightarrow> T2"
    and t2: "smono_env (\<lbrace>2 : A2\<rbrace> \<lbrace>1 : A1\<rbrace> \<lbrace>0 : A0\<rbrace> E0) \<triangleright> Lam 3 (Lam 4 np_body) : T2"
    using t1 by (rule sd_Lam_monoE)
  obtain A3 T3 where e3: "T2 = A3 \<rightarrow> T3"
    and t3: "smono_env (\<lbrace>3 : A3\<rbrace> \<lbrace>2 : A2\<rbrace> \<lbrace>1 : A1\<rbrace> \<lbrace>0 : A0\<rbrace> E0) \<triangleright> Lam 4 np_body : T3"
    using t2 by (rule sd_Lam_monoE)
  define Eb where "Eb = \<lbrace>3 : A3\<rbrace> \<lbrace>2 : A2\<rbrace> \<lbrace>1 : A1\<rbrace> \<lbrace>0 : A0\<rbrace> E0"
  obtain A4 B where e4: "T3 = A4 \<rightarrow> B" and tb: "smono_env (\<lbrace>4 : A4\<rbrace> Eb) \<triangleright> np_body : B"
    using t3 unfolding Eb_def[symmetric] by (rule sd_Lam_monoE)
  let ?Eb = "\<lbrace>4 : A4\<rbrace> Eb"
  from tb obtain H where tN: "smono_env ?Eb \<triangleright> Extn np_L 4 Id : TEnv H"
    and tK: "closure H (Ftv_env (smono_env ?Eb)) \<triangleright> np_K : B"
    unfolding np_body_def by (auto elim: sdtyping_CompE)
  from tN obtain TL C H' where tL: "smono_env ?Eb \<triangleright> np_L : TL"
    and tId: "smono_env ?Eb \<triangleright> Id : TEnv (\<lbrace>4 : C\<rbrace> H')" and H: "H = \<lbrace>4 : TL\<rbrace> H'"
    by (auto elim: sdtyping_ExtnE)
  from tId have eId: "\<lbrace>4 : C\<rbrace> H' = ?Eb" by (auto elim: sdtyping_IdE)
  have lH: "elookup H x = elookup ?Eb x" if "x \<noteq> 4" for x
  proof -
    have "elookup H x = elookup H' x" using that by (simp add: H)
    also have "\<dots> = elookup (\<lbrace>4 : C\<rbrace> H') x" using that by simp
    finally show ?thesis by (simp only: eId)
  qed
  have l1: "elookup H 1 = Some A1" using lH[of 1] by (simp add: Eb_def)
  have l2: "elookup H 2 = Some A2" using lH[of 2] by (simp add: Eb_def)
  have vH: "valid_env H" using tN by (auto dest: sdtyping_valid)
  from tL obtain AL BL where TL: "TL = AL \<rightarrow> BL"
    and tLb: "smono_env (\<lbrace>0 : AL\<rbrace> ?Eb) \<triangleright> Extn (Var 3) 5 (Var 0) : BL"
    unfolding np_L_def by (rule sd_Lam_monoE)
  from tLb obtain Cu R where t0': "smono_env (\<lbrace>0 : AL\<rbrace> ?Eb) \<triangleright> Var 0 : TEnv (\<lbrace>5 : Cu\<rbrace> R)"
    by (auto elim: sdtyping_ExtnE)
  have AL: "AL = TEnv (\<lbrace>5 : Cu\<rbrace> R)" using sd_Var_monoE[OF t0'] by simp
  let ?F = "Ftv_env (smono_env ?Eb)"
  let ?Qc = "Abs_fset (clos_vars H ?F)"
  have tK': "sforall_set ?Qc H \<triangleright> np_K : B" using tK by (simp only: closure_sforall_set)
  have use: "\<exists>E. Ax = TEnv E \<and> edom E = edom (\<lbrace>5 : Cu\<rbrace> R) \<and> erow E = erow R"
    if tu: "sforall_set ?Qc H \<triangleright> Comp (Var 6) (App (Var 4) (Var x)) : Y" and lx: "elookup H x = Some Ax"
      and x4: "x \<noteq> 4" for x Ax Y
  proof -
    from tu obtain H1 where tapp: "sforall_set ?Qc H \<triangleright> App (Var 4) (Var x) : TEnv H1"
      by (auto elim: sdtyping_CompE)
    from tapp obtain W where t4: "sforall_set ?Qc H \<triangleright> Var 4 : W \<rightarrow> TEnv H1"
      and tx: "sforall_set ?Qc H \<triangleright> Var x : W"
      by (auto elim: sdtyping_AppE)
    obtain f where vf: "\<forall>i. valid_ty (f i)"
      and l4: "elookup (esubst (qsubst (fset ?Qc) f) H) 4 = Some (W \<rightarrow> TEnv H1)"
      using t4 by (rule sforall_set_VarE)
    obtain g where vg: "\<forall>i. valid_ty (g i)" and lxg: "elookup (esubst (qsubst (fset ?Qc) g) H) x = Some W"
      using tx by (rule sforall_set_VarE)
    have vqf: "valid_subst (qsubst (fset ?Qc) f)" using vf by (intro valid_qsubst) simp_all
    have vqg: "valid_subst (qsubst (fset ?Qc) g)" using vg by (intro valid_qsubst) simp_all
    have l4H: "elookup H 4 = Some (AL \<rightarrow> BL)" by (simp add: H TL)
    have "elookup (esubst (qsubst (fset ?Qc) f) H) 4 = Some (tsubst (qsubst (fset ?Qc) f) (AL \<rightarrow> BL))"
      using vqf vH l4H by (rule elookup_esubst_valid)
    with l4 have W: "W = tsubst (qsubst (fset ?Qc) f) AL" by simp
    have "elookup (esubst (qsubst (fset ?Qc) g) H) x = Some (tsubst (qsubst (fset ?Qc) g) Ax)"
      using vqg vH lx by (rule elookup_esubst_valid)
    moreover have "tsubst (qsubst (fset ?Qc) g) Ax = Ax"
    proof (rule tsubst_qsubst_idle, intro ballI notI)
      fix b
      assume bQ: "b \<in> fset ?Qc" and bA: "Inl b \<in> ftv Ax"
      have "b \<in> clos_vars H ?F" using bQ by (simp add: Abs_fset_inverse)
      then have "b \<notin> ?F" by (simp add: clos_vars_def)
      moreover have "Inl b \<in> ftv_env ?Eb"
      proof -
        have "elookup ?Eb x = Some Ax" using lx lH[OF x4] by simp
        then have "ftv Ax \<subseteq> ftv_env ?Eb" by (rule ftv_elookup_subset)
        with bA show ?thesis by blast
      qed
      ultimately show False by (simp add: Ftv_env_smono)
    qed
    ultimately have WA: "W = Ax" using lxg by simp
    define E where "E = esubst (qsubst (fset ?Qc) f) (\<lbrace>5 : Cu\<rbrace> R)"
    have "Ax = TEnv E" using W WA by (simp add: AL E_def)
    moreover have "edom E = edom (\<lbrace>5 : Cu\<rbrace> R)" by (simp add: E_def edom_esubst qsubst_def id_subst_def)
    moreover have "erow E = erow R" by (simp add: E_def qsubst_def id_subst_def)
    ultimately show ?thesis by blast
  qed
  from tK' obtain Z where u1: "sforall_set ?Qc H \<triangleright> Comp (Var 6) (App (Var 4) (Var 1)) : Z \<rightarrow> B"
    and u2: "sforall_set ?Qc H \<triangleright> Comp (Var 6) (App (Var 4) (Var 2)) : Z"
    unfolding np_K_def by (auto elim: sdtyping_AppE)
  obtain E1 where A1: "A1 = TEnv E1" and d1: "edom E1 = edom (\<lbrace>5 : Cu\<rbrace> R)" and r1: "erow E1 = erow R"
    using use[OF u1 l1] by auto
  obtain E2 where A2: "A2 = TEnv E2" and d2: "edom E2 = edom (\<lbrace>5 : Cu\<rbrace> R)" and r2: "erow E2 = erow R"
    using use[OF u2 l2] by auto
  have "tsubst \<theta> (TVar 0) = A0 \<rightarrow> TEnv E1 \<rightarrow> TEnv E2 \<rightarrow> A3 \<rightarrow> A4 \<rightarrow> B"
    by (simp only: e0 e1 e2 e3 e4 A1 A2)
  moreover have "edom E1 = edom E2" by (simp add: d1 d2)
  moreover have "erow E1 = erow E2" by (simp add: r1 r2)
  ultimately show ?thesis by (rule that)
qed

text \<open>No typing of \<open>Q'\<close> is more general than both typings above, even with substitutions
  \<open>\<mu>A\<close>, \<open>\<mu>B\<close> that are not valid.  The image by \<open>\<mu>A\<close> of the type of \<open>e\<^sub>1\<close> has no binding of \<open>w\<close>,
  so the type of \<open>e\<^sub>1\<close> has none.  Then the images by \<open>\<mu>B\<close> of the types of \<open>e\<^sub>1\<close> and \<open>e\<^sub>2\<close>, which
  have the same bound variables and the same tail, bind \<open>w\<close> with the same type, whereas the
  second typing binds \<open>w\<close> with different types.\<close>

lemma np_not_more_general:
  assumes ty: "ssubst_env \<theta> (sforall_set {||} (Env fmempty np_rho0)) \<triangleright> np_Q : tsubst \<theta> (TVar 0)"
    and mA: "\<forall>v \<in> {Inr np_rho0, Inl 0}.
      vimg (np_sub (TVar 10 \<rightarrow> np_A1 \<rightarrow> np_A2 \<rightarrow> TVar 13 \<rightarrow> TVar 14 \<rightarrow> TVar 22) np_E0) v = tsubst \<mu>A (vimg \<theta> v)"
    and mB: "\<forall>v \<in> {Inr np_rho0, Inl 0}.
      vimg (np_sub (TVar 10 \<rightarrow> np_B1 \<rightarrow> np_B2 \<rightarrow> TVar 13 \<rightarrow> TVar 14 \<rightarrow> TVar 22) np_E0) v = tsubst \<mu>B (vimg \<theta> v)"
  shows False
proof -
  obtain A0 E1 E2 A3 A4 B where sh: "tsubst \<theta> (TVar 0) = A0 \<rightarrow> TEnv E1 \<rightarrow> TEnv E2 \<rightarrow> A3 \<rightarrow> A4 \<rightarrow> B"
    and d: "edom E1 = edom E2" and r: "erow E1 = erow E2"
    using ty by (rule np_shape)
  have inst: "TEnv (esubst \<mu> E1) = T1 \<and> TEnv (esubst \<mu> E2) = T2"
    if "\<forall>v \<in> {Inr np_rho0, Inl 0}.
      vimg (np_sub (TVar 10 \<rightarrow> T1 \<rightarrow> T2 \<rightarrow> TVar 13 \<rightarrow> TVar 14 \<rightarrow> TVar 22) np_E0) v = tsubst \<mu> (vimg \<theta> v)"
    for T1 T2 \<mu>
  proof -
    let ?T = "TVar 10 \<rightarrow> T1 \<rightarrow> T2 \<rightarrow> TVar 13 \<rightarrow> TVar 14 \<rightarrow> TVar 22"
    from that have "vimg (np_sub ?T np_E0) (Inl 0) = tsubst \<mu> (vimg \<theta> (Inl 0))" by simp
    then have "?T = tsubst \<mu> (fst \<theta> 0)" by (simp add: np_sub_def id_subst_def)
    moreover have "fst \<theta> 0 = A0 \<rightarrow> TEnv E1 \<rightarrow> TEnv E2 \<rightarrow> A3 \<rightarrow> A4 \<rightarrow> B" using sh by simp
    ultimately show ?thesis by simp
  qed
  have a1: "TEnv (esubst \<mu>A E1) = np_A1" using inst[OF mA] by blast
  have b1: "TEnv (esubst \<mu>B E1) = np_B1" and b2: "TEnv (esubst \<mu>B E2) = np_B2"
    using inst[OF mB] by blast+
  show False
  proof (cases "7 |\<in>| edom E1")
    case True
    then have "7 |\<in>| edom (esubst \<mu>A E1)" by (simp add: edom_esubst)
    with a1 show False by (simp add: np_A1_def)
  next
    case False
    have "elookup (esubst \<mu>B E1) 7 = elookup (snd \<mu>B (erow E1)) 7" using False by (rule elookup_esubst_notin)
    moreover have "elookup (esubst \<mu>B E2) 7 = elookup (snd \<mu>B (erow E2)) 7"
      using False d by (intro elookup_esubst_notin) simp
    ultimately have "elookup (esubst \<mu>B E1) 7 = elookup (esubst \<mu>B E2) 7" by (simp add: r)
    moreover have "esubst \<mu>B E1 = \<lbrace>5 : TVar 11\<rbrace> \<lbrace>6 : TVar 21 \<rightarrow> TVar 22\<rbrace> \<lbrace>7 : TVar 23\<rbrace> Env fmempty np_rhoR"
      using b1 by (simp add: np_B1_def)
    moreover have "esubst \<mu>B E2 = \<lbrace>5 : TVar 12\<rbrace> \<lbrace>6 : TVar 21\<rbrace> \<lbrace>7 : TVar 24\<rbrace> Env fmempty np_rhoR"
      using b2 by (simp add: np_B2_def)
    ultimately show False by simp
  qed
qed

text \<open>So there is no principal typing in the sense of Theorem 9: no typing \<open>\<theta>\<close> of \<open>Q'\<close> is more
  general than every typing \<open>\<tau>\<close> (with \<open>\<tau> = \<theta>\<mu>\<close> on \<open>Ftv(\<forall>\<emptyset>.\<rho>\<^sub>0) \<union> Ftv(\<alpha>) = {\<rho>\<^sub>0, \<alpha>}\<close> for a valid \<open>\<mu>\<close>).
  Hence no sound algorithm (one whose results are typings, as by Theorem 7) can satisfy Theorem 9
  for \<open>Q'\<close>.\<close>

theorem np_no_principal:
  defines "S \<equiv> {\<tau>. valid_subst \<tau> \<and>
    ssubst_env \<tau> (sforall_set {||} (Env fmempty np_rho0)) \<triangleright> np_Q : tsubst \<tau> (TVar 0)}"
  shows "\<not> (\<exists>\<theta> \<in> S. \<forall>\<tau> \<in> S. \<exists>\<mu>. valid_subst \<mu> \<and>
      (\<forall>v \<in> {Inr np_rho0, Inl 0}. vimg \<tau> v = tsubst \<mu> (vimg \<theta> v)))"
proof
  assume "\<exists>\<theta> \<in> S. \<forall>\<tau> \<in> S. \<exists>\<mu>. valid_subst \<mu> \<and>
      (\<forall>v \<in> {Inr np_rho0, Inl 0}. vimg \<tau> v = tsubst \<mu> (vimg \<theta> v))"
  then obtain \<theta> where \<theta>S: "\<theta> \<in> S"
    and pr: "\<forall>\<tau> \<in> S. \<exists>\<mu>. valid_subst \<mu> \<and> (\<forall>v \<in> {Inr np_rho0, Inl 0}. vimg \<tau> v = tsubst \<mu> (vimg \<theta> v))"
    by blast
  from \<theta>S have ty: "ssubst_env \<theta> (sforall_set {||} (Env fmempty np_rho0)) \<triangleright> np_Q : tsubst \<theta> (TVar 0)"
    by (simp add: S_def)
  have SA: "np_sub (TVar 10 \<rightarrow> np_A1 \<rightarrow> np_A2 \<rightarrow> TVar 13 \<rightarrow> TVar 14 \<rightarrow> TVar 22) np_E0 \<in> S"
    using np_typing_A by (simp add: S_def)
  have SB: "np_sub (TVar 10 \<rightarrow> np_B1 \<rightarrow> np_B2 \<rightarrow> TVar 13 \<rightarrow> TVar 14 \<rightarrow> TVar 22) np_E0 \<in> S"
    using np_typing_B by (simp add: S_def)
  from bspec[OF pr SA] obtain \<mu>A where mA: "\<forall>v \<in> {Inr np_rho0, Inl 0}.
      vimg (np_sub (TVar 10 \<rightarrow> np_A1 \<rightarrow> np_A2 \<rightarrow> TVar 13 \<rightarrow> TVar 14 \<rightarrow> TVar 22) np_E0) v = tsubst \<mu>A (vimg \<theta> v)"
    by blast
  from bspec[OF pr SB] obtain \<mu>B where mB: "\<forall>v \<in> {Inr np_rho0, Inl 0}.
      vimg (np_sub (TVar 10 \<rightarrow> np_B1 \<rightarrow> np_B2 \<rightarrow> TVar 13 \<rightarrow> TVar 14 \<rightarrow> TVar 22) np_E0) v = tsubst \<mu>B (vimg \<theta> v)"
    by blast
  show False by (rule np_not_more_general[OF ty mA mB])
qed

subsection \<open>Every run of infer fails\<close>

lemma valid_ty_elookup: "valid_env E \<Longrightarrow> elookup E x = Some A \<Longrightarrow> valid_ty A"
  by (cases E) auto

text \<open>A step of infer through \<open>\<lambda>x.M\<close> when the context has no \<open>x\<close>-binding and \<open>x\<close> is not
  prohibited for its tail: the body is inferred in a context that binds \<open>x\<close> too, and whose tail
  has \<open>x\<close> as a prohibited variable.\<close>

lemma np_lam_step:
  assumes run: "infer {||} E (Lam x M) C V (Some (\<theta>, V'))" and inv: "infer_inv {||} E C V"
    and d: "edom E = D" and p: "pvar (erow E) = P" and xD: "x |\<notin>| D" and xP: "x |\<notin>| P"
  obtains E' C' W \<theta>' W' where "infer {||} E' M C' W (Some (\<theta>', W'))" and "infer_inv {||} E' C' W"
    and "edom E' = finsert x D" and "pvar (erow E') = finsert x P"
proof -
  have xe: "x |\<notin>| edom E" using d xD by simp
  have xp: "x |\<notin>| pvar (erow E)" using p xP by simp
  have xn: "elookup E x = None" using xe by (simp add: elookup_None_iff)
  obtain \<alpha> \<beta> \<gamma> \<rho> r1 where fr: "Inl \<alpha> |\<notin>| V" "Inl \<beta> |\<notin>| V" "Inl \<gamma> |\<notin>| V" "\<alpha> \<noteq> \<beta>" "\<alpha> \<noteq> \<gamma>" "\<beta> \<noteq> \<gamma>"
      "Inr \<rho> |\<notin>| V" and p\<rho>: "pvar \<rho> = finsert x (pvar (erow E))"
    and r1: "infer {||} (\<lbrace>x : TVar \<alpha>\<rbrace> env_drop x (esubst (esingle (erow E) (\<lbrace>x : TVar \<gamma>\<rbrace> Env fmempty \<rho>)) E)) M
      (TVar \<beta>) (finsert (Inl \<alpha>) (finsert (Inl \<beta>) (finsert (Inl \<gamma>) (finsert (Inr \<rho>) V)))) r1"
    and c: "case r1 of None \<Rightarrow> Some (\<theta>, V') = None | Some (\<theta>\<^sub>1, V\<^sub>1) \<Rightarrow> (\<exists>r2.
       unify (tsubst \<theta>\<^sub>1 (tsubst (esingle (erow E) (\<lbrace>x : TVar \<gamma>\<rbrace> Env fmempty \<rho>)) C))
         (tsubst \<theta>\<^sub>1 (TVar \<alpha> \<rightarrow> TVar \<beta>)) V\<^sub>1 r2 \<and>
       Some (\<theta>, V') = map_option (\<lambda>(\<theta>\<^sub>2, V\<^sub>2). (esingle (erow E) (\<lbrace>x : TVar \<gamma>\<rbrace> Env fmempty \<rho>) \<circ>\<^sub>s \<theta>\<^sub>1 \<circ>\<^sub>s \<theta>\<^sub>2, V\<^sub>2)) r2)"
    using run xn xp by (rule infer_LamE_unbound)
  obtain \<theta>\<^sub>1 V\<^sub>1 where s: "r1 = Some (\<theta>\<^sub>1, V\<^sub>1)"
  proof (cases r1)
    case None
    with c show ?thesis by simp
  next
    case (Some q)
    then show ?thesis by (cases q) (auto intro: that)
  qed
  let ?\<sigma> = "esingle (erow E) (\<lbrace>x : TVar \<gamma>\<rbrace> Env fmempty \<rho>)"
  note LU = LamU_subst[OF inv xp fr(3) fr(7) p\<rho>]
  have aW: "Inl \<alpha> |\<notin>| finsert (Inl \<gamma>) (finsert (Inr \<rho>) V)" using fr by simp
  have bW: "Inl \<beta> |\<notin>| finsert (Inl \<gamma>) (finsert (Inr \<rho>) V)" using fr by simp
  note LI = Lam_inv(1)[OF LU(3) LU(2) aW bW fr(4)]
  show ?thesis
  proof (rule that)
    show "infer {||} (\<lbrace>x : TVar \<alpha>\<rbrace> env_drop x (esubst ?\<sigma> E)) M (TVar \<beta>)
        (finsert (Inl \<alpha>) (finsert (Inl \<beta>) (finsert (Inl \<gamma>) (finsert (Inr \<rho>) V)))) (Some (\<theta>\<^sub>1, V\<^sub>1))"
      using r1 by (simp only: s)
    show "infer_inv {||} (\<lbrace>x : TVar \<alpha>\<rbrace> env_drop x (esubst ?\<sigma> E)) (TVar \<beta>)
        (finsert (Inl \<alpha>) (finsert (Inl \<beta>) (finsert (Inl \<gamma>) (finsert (Inr \<rho>) V))))"
      by (rule LI)
    show "edom (\<lbrace>x : TVar \<alpha>\<rbrace> env_drop x (esubst ?\<sigma> E)) = finsert x D"
      using d by (auto simp: edom_esubst esingle_def)
    show "pvar (erow (\<lbrace>x : TVar \<alpha>\<rbrace> env_drop x (esubst ?\<sigma> E))) = finsert x P"
      using p\<rho> p by (simp add: esingle_def)
  qed
qed

text \<open>A typing of \<open>(L'/z)\<cdot>id\<close>, the term of the first call of infer on the body, in a monomorphic
  context that binds \<open>e\<close>, \<open>a\<close> and \<open>z\<close>: the argument type of \<open>L'\<close> has only the binding of \<open>u\<close>.\<close>

definition np_rho9 :: evar where "np_rho9 = EVar {|5|} 0"

lemma np_first_typing:
  assumes vE: "valid_env E" and l0: "elookup E 0 = Some C0" and l3: "elookup E 3 = Some A3"
    and l4: "elookup E 4 = Some C4"
  defines "G \<equiv> \<lbrace>4 : TEnv (\<lbrace>5 : TVar 0\<rbrace> Env fmempty np_rho9) \<rightarrow> TEnv (\<lbrace>5 : A3\<rbrace> Env fmempty np_rho9)\<rbrace> env_drop 4 E"
  shows "smono_env E \<triangleright> Extn np_L 4 Id : TEnv G" and "valid_env G"
proof -
  let ?Ta = "TEnv (\<lbrace>5 : TVar 0\<rbrace> Env fmempty np_rho9)"
  let ?Tr = "TEnv (\<lbrace>5 : A3\<rbrace> Env fmempty np_rho9)"
  have vA3: "valid_ty A3" using vE l3 by (rule valid_ty_elookup)
  have vC0: "valid_ty C0" using vE l0 by (rule valid_ty_elookup)
  have vTa: "valid_ty ?Ta" by (simp add: np_rho9_def)
  have vTr: "valid_ty ?Tr" using vA3 by (simp add: np_rho9_def)
  have p0: "0 |\<in>| pvar (erow E)" using vE by (rule edom_pvar) (use l0 elookup_None_iff[of E 0] in auto)
  have p4: "4 |\<in>| pvar (erow E)" using vE by (rule edom_pvar) (use l4 elookup_None_iff[of E 4] in auto)
  define E0 where "E0 = env_drop 0 E"
  have eE0: "\<lbrace>0 : C0\<rbrace> E0 = E" unfolding E0_def using l0 by (rule env_ext_drop)
  have vE0: "valid_env (\<lbrace>0 : ?Ta\<rbrace> E0)" unfolding E0_def using vE p0 vTa by (rule valid_ext_drop)
  have t3: "smono_env (\<lbrace>0 : ?Ta\<rbrace> E0) \<triangleright> Var 3 : A3" using vE0 by (rule sd_Var_mono) (simp add: E0_def l3)
  have t0: "smono_env (\<lbrace>0 : ?Ta\<rbrace> E0) \<triangleright> Var 0 : ?Ta" using vE0 by (rule sd_Var_mono) simp
  have "smono_env (\<lbrace>0 : ?Ta\<rbrace> E0) \<triangleright> Extn (Var 3) 5 (Var 0) : ?Tr"
    by (rule sd_Extn'[OF t3 t0 refl]) simp_all
  then have "smono_env (\<lbrace>0 : C0\<rbrace> E0) \<triangleright> Lam 0 (Extn (Var 3) 5 (Var 0)) : ?Ta \<rightarrow> ?Tr"
    using vC0 by (rule sd_Lam_mono)
  then have tL: "smono_env E \<triangleright> np_L : ?Ta \<rightarrow> ?Tr" by (simp only: eE0 np_L_def)
  have tId: "smono_env E \<triangleright> Id : TEnv E" using vE by (rule sd_Id_mono)
  have eE4: "E = \<lbrace>4 : C4\<rbrace> env_drop 4 E" using l4 by (rule env_ext_drop[symmetric])
  show "smono_env E \<triangleright> Extn np_L 4 Id : TEnv G"
    unfolding G_def by (rule sd_Extn'[OF tL tId eE4]) simp_all
  show "valid_env G" unfolding G_def using vE p4 by (rule valid_ext_drop) (use vTa vTr in simp)
qed

text \<open>No run of infer succeeds on the body \<open>K \<circ> ((L'/z)\<cdot>id)\<close> in a context that binds \<open>e\<close>, \<open>a\<close> and
  \<open>z\<close>.  The first call is principal (Theorem 9 for the term without composition), so the type of
  \<open>z\<close> it returns is \<open>{u : \<gamma>}\<rho>\<^sub>6 \<rightarrow> {u : \<delta>}\<rho>\<^sub>6\<close> with the environment type variable \<open>\<rho>\<^sub>6\<close>, which the
  closure does not quantify.  In the second call, both uses of \<open>z\<close> give \<open>y\<close> the type of its
  binding in \<open>\<rho>\<^sub>6\<theta>\<^sub>2\<close>, which the instances leave unchanged, so \<open>y \<circ> (z e\<^sub>1)\<close> and \<open>y \<circ> (z e\<^sub>2)\<close> have the
  same type \<open>Z\<close>, and \<open>Z = Z \<rightarrow> B\<close>.\<close>

lemma np_body_fails:
  assumes run: "infer {||} E np_body B V (Some (\<theta>, V'))" and inv: "infer_inv {||} E B V"
    and e0: "0 |\<in>| edom E" and e3: "3 |\<in>| edom E" and e4: "4 |\<in>| edom E"
  shows False
proof -
  from run obtain \<rho>\<^sub>1 \<theta>\<^sub>1 V\<^sub>1 \<theta>\<^sub>2 where \<rho>\<^sub>1: "Inr \<rho>\<^sub>1 |\<notin>| V" "pvar \<rho>\<^sub>1 = {||}"
    and r1: "infer {||} E (Extn np_L 4 Id) (TEnv (Env fmempty \<rho>\<^sub>1)) (finsert (Inr \<rho>\<^sub>1) V) (Some (\<theta>\<^sub>1, V\<^sub>1))"
    and r2: "infer (comp_qvars {||} E \<theta>\<^sub>1 \<rho>\<^sub>1) (snd \<theta>\<^sub>1 \<rho>\<^sub>1) np_K (tsubst \<theta>\<^sub>1 B) V\<^sub>1 (Some (\<theta>\<^sub>2, V'))"
    unfolding np_body_def by (rule infer_Comp_SomeE)
  note CI = Comp_inv[OF inv \<rho>\<^sub>1]
  have inv1: "infer_inv {||} E (TEnv (Env fmempty \<rho>\<^sub>1)) (finsert (Inr \<rho>\<^sub>1) V)" by (rule CI(1))
  have res1: "infer_res {||} E (TEnv (Env fmempty \<rho>\<^sub>1)) (finsert (Inr \<rho>\<^sub>1) V) \<theta>\<^sub>1 V\<^sub>1"
    using r1 inv1 refl by (rule infer_res_Some)
  have v\<theta>1: "valid_subst \<theta>\<^sub>1" using res1 by (simp add: infer_res_def res_on_def)
  have vE: "valid_env E" using inv by (simp add: infer_inv_def)
  obtain C0 where l0: "elookup E 0 = Some C0" using e0 elookup_None_iff[of E 0] by auto
  obtain A3 where l3: "elookup E 3 = Some A3" using e3 elookup_None_iff[of E 3] by auto
  obtain C4 where l4: "elookup E 4 = Some C4" using e4 elookup_None_iff[of E 4] by auto
  define G where
    "G = \<lbrace>4 : TEnv (\<lbrace>5 : TVar 0\<rbrace> Env fmempty np_rho9) \<rightarrow> TEnv (\<lbrace>5 : A3\<rbrace> Env fmempty np_rho9)\<rbrace> env_drop 4 E"
  note FT = np_first_typing[OF vE l0 l3 l4]
  have tG: "smono_env E \<triangleright> Extn np_L 4 Id : TEnv G" unfolding G_def by (rule FT(1))
  have vG: "valid_env G" unfolding G_def by (rule FT(2))
  \<comment> \<open>Step 1: the first call is principal (Theorem 9 for the term without composition).\<close>
  let ?\<tau> = "(fst id_subst, (snd id_subst)(\<rho>\<^sub>1 := G))"
  have v\<tau>: "valid_subst ?\<tau>" by (rule valid_subst_snd_upd[OF valid_id_subst vG]) (use \<rho>\<^sub>1(2) in simp_all)
  have As\<tau>: "\<forall>a \<in> fset {||}. Inl a \<notin> svar ?\<tau>" by simp
  have \<rho>\<^sub>1E: "Inr \<rho>\<^sub>1 \<notin> ftv_env E" using \<rho>\<^sub>1(1) inv by (auto simp: infer_inv_def)
  have e\<tau>E: "esubst ?\<tau> E = E"
  proof -
    have "esubst ?\<tau> E = esubst id_subst E"
    proof (rule sagree_esubst, intro ballI)
      fix v
      assume "v \<in> ftv_env E"
      then have "v \<noteq> Inr \<rho>\<^sub>1" using \<rho>\<^sub>1E by blast
      then show "vimg ?\<tau> v = vimg id_subst v" by (cases v) auto
    qed
    then show ?thesis by simp
  qed
  have ty1: "sforall_set {||} (esubst ?\<tau> E) \<triangleright> Extn np_L 4 Id : tsubst ?\<tau> (TEnv (Env fmempty \<rho>\<^sub>1))"
  proof -
    have "tsubst ?\<tau> (TEnv (Env fmempty \<rho>\<^sub>1)) = TEnv G" by (simp add: id_subst_def)
    with tG show ?thesis by (simp only: e\<tau>E sforall_set_empty)
  qed
  obtain \<theta>\<^sub>1' V\<^sub>1' \<mu>\<^sub>1 where r1S: "Some (\<theta>\<^sub>1, V\<^sub>1) = Some (\<theta>\<^sub>1', V\<^sub>1')" and v\<mu>1: "valid_subst \<mu>\<^sub>1"
    and m1: "\<forall>v \<in> (ftv_env E - Inl ` fset {||}) \<union> ftv (TEnv (Env fmempty \<rho>\<^sub>1)).
      vimg ?\<tau> v = tsubst \<mu>\<^sub>1 (vimg \<theta>\<^sub>1' v)"
    by (rule complete_forD[OF complete_comp_free[OF comp_free_np_L] inv1 v\<tau> As\<tau> ty1 r1])
  from r1S have \<theta>\<^sub>1': "\<theta>\<^sub>1' = \<theta>\<^sub>1" by simp
  have eG: "esubst \<mu>\<^sub>1 (snd \<theta>\<^sub>1 \<rho>\<^sub>1) = G"
  proof -
    have "Inr \<rho>\<^sub>1 \<in> (ftv_env E - Inl ` fset {||}) \<union> ftv (TEnv (Env fmempty \<rho>\<^sub>1))" by simp
    with m1 have "vimg ?\<tau> (Inr \<rho>\<^sub>1) = tsubst \<mu>\<^sub>1 (vimg \<theta>\<^sub>1' (Inr \<rho>\<^sub>1))" by blast
    then show ?thesis using \<theta>\<^sub>1' by (simp add: id_subst_def)
  qed
  \<comment> \<open>Step 2: the shape of the result of the first call (Theorem 7).\<close>
  have sound1: "smono_env (esubst \<theta>\<^sub>1 E) \<triangleright> Extn np_L 4 Id : TEnv (snd \<theta>\<^sub>1 \<rho>\<^sub>1)"
  proof -
    have "sforall_set {||} (esubst \<theta>\<^sub>1 E) \<triangleright> Extn np_L 4 Id : TEnv (snd \<theta>\<^sub>1 \<rho>\<^sub>1)"
      using Theorem_7[OF r1 inv1] by (simp only: Lemma_9(5)[OF r1 inv1] tsubst_TEnv esubst_var)
    then show ?thesis by (simp only: sforall_set_empty)
  qed
  from sound1 obtain TL H' where sh: "snd \<theta>\<^sub>1 \<rho>\<^sub>1 = \<lbrace>4 : TL\<rbrace> H'"
    and tL1: "smono_env (esubst \<theta>\<^sub>1 E) \<triangleright> np_L : TL" and x4H: "4 |\<notin>| edom H'"
    by (auto elim: sdtyping_ExtnE)
  from tL1 obtain AL BL where TL: "TL = AL \<rightarrow> BL"
    and tLb: "smono_env (\<lbrace>0 : AL\<rbrace> esubst \<theta>\<^sub>1 E) \<triangleright> Extn (Var 3) 5 (Var 0) : BL"
    unfolding np_L_def by (rule sd_Lam_monoE)
  from tLb obtain A5 Cu H2 where BL: "BL = TEnv (\<lbrace>5 : A5\<rbrace> H2)"
    and t0': "smono_env (\<lbrace>0 : AL\<rbrace> esubst \<theta>\<^sub>1 E) \<triangleright> Var 0 : TEnv (\<lbrace>5 : Cu\<rbrace> H2)" and x5: "5 |\<notin>| edom H2"
    by (auto elim: sdtyping_ExtnE)
  have AL: "AL = TEnv (\<lbrace>5 : Cu\<rbrace> H2)" using sd_Var_monoE[OF t0'] by simp
  \<comment> \<open>Step 3: the argument type of \<open>z\<close> in the result has only the binding of \<open>u\<close>.\<close>
  have vS1: "valid_env (snd \<theta>\<^sub>1 \<rho>\<^sub>1)" using v\<theta>1 by (rule valid_substD(2))
  have vTL: "valid_ty TL" using vS1 x4H by (simp add: sh valid_env_ext)
  have "valid_env (\<lbrace>5 : Cu\<rbrace> H2)" using vTL by (simp add: TL AL)
  then have x5p: "5 |\<in>| pvar (erow H2)" using x5 by (simp add: valid_env_ext)
  have lk4: "elookup (snd \<theta>\<^sub>1 \<rho>\<^sub>1) 4 = Some (AL \<rightarrow> BL)" by (simp add: sh TL)
  have "elookup (esubst \<mu>\<^sub>1 (snd \<theta>\<^sub>1 \<rho>\<^sub>1)) 4 = Some (tsubst \<mu>\<^sub>1 (AL \<rightarrow> BL))"
    using v\<mu>1 vS1 lk4 by (rule elookup_esubst_valid)
  then have "tsubst \<mu>\<^sub>1 AL = TEnv (\<lbrace>5 : TVar 0\<rbrace> Env fmempty np_rho9)" by (simp add: eG G_def)
  then have e5: "esubst \<mu>\<^sub>1 (\<lbrace>5 : Cu\<rbrace> H2) = \<lbrace>5 : TVar 0\<rbrace> Env fmempty np_rho9" by (simp add: AL)
  have "edom (esubst \<mu>\<^sub>1 (\<lbrace>5 : Cu\<rbrace> H2)) = {|5|}" by (simp add: e5)
  then have "edom H2 |\<subseteq>| {|5|}" by (auto simp: edom_esubst)
  with x5 have eH2: "edom H2 = {||}" by auto
  have "H2 = Env fmempty (erow H2)"
    by (rule env_eqI) (use eH2 in \<open>simp_all add: elookup_None_iff\<close>)
  then obtain \<rho>\<^sub>6 where H2e: "H2 = Env fmempty \<rho>\<^sub>6" by blast
  have x6: "5 |\<in>| pvar \<rho>\<^sub>6" using x5p by (simp add: H2e)
  \<comment> \<open>Step 4: the second call would type \<open>K\<close> (Theorem 7).\<close>
  let ?Bs = "comp_qvars {||} E \<theta>\<^sub>1 \<rho>\<^sub>1"
  have inv2: "infer_inv ?Bs (snd \<theta>\<^sub>1 \<rho>\<^sub>1) (tsubst \<theta>\<^sub>1 B) V\<^sub>1" using res1 by (rule CI(2))
  have res2: "infer_res ?Bs (snd \<theta>\<^sub>1 \<rho>\<^sub>1) (tsubst \<theta>\<^sub>1 B) V\<^sub>1 \<theta>\<^sub>2 V'"
    using r2 inv2 refl by (rule infer_res_Some)
  have v\<theta>2: "valid_subst \<theta>\<^sub>2" using res2 by (simp add: infer_res_def res_on_def)
  have Bs2: "\<forall>\<beta> \<in> fset ?Bs. Inl \<beta> \<notin> svar \<theta>\<^sub>2" using res2 inv2 by (rule infer_res_As)
  let ?F2 = "esubst \<theta>\<^sub>2 (snd \<theta>\<^sub>1 \<rho>\<^sub>1)"
  have T7: "sforall_set ?Bs ?F2 \<triangleright> np_K : tsubst \<theta>\<^sub>2 (tsubst \<theta>\<^sub>1 B)"
    using Theorem_7[OF r2 inv2] by (simp only: Lemma_9(5)[OF r2 inv2])
  from T7 obtain Z where u1: "sforall_set ?Bs ?F2 \<triangleright> Comp (Var 6) (App (Var 4) (Var 1)) : Z \<rightarrow> tsubst \<theta>\<^sub>2 (tsubst \<theta>\<^sub>1 B)"
    and u2: "sforall_set ?Bs ?F2 \<triangleright> Comp (Var 6) (App (Var 4) (Var 2)) : Z"
    unfolding np_K_def by (auto elim: sdtyping_AppE)
  let ?W = "snd \<theta>\<^sub>2 \<rho>\<^sub>6"
  have eBL: "tsubst \<theta>\<^sub>2 BL = TEnv (\<lbrace>5 : tsubst \<theta>\<^sub>2 A5\<rbrace> ?W)"
  proof -
    have x6': "5 |\<in>| pvar (erow (Env fmempty \<rho>\<^sub>6))" using x6 by simp
    have "esubst \<theta>\<^sub>2 (\<lbrace>5 : A5\<rbrace> Env fmempty \<rho>\<^sub>6) = \<lbrace>5 : tsubst \<theta>\<^sub>2 A5\<rbrace> esubst \<theta>\<^sub>2 (Env fmempty \<rho>\<^sub>6)"
      using v\<theta>2 x6' by (rule esubst_ext)
    then show ?thesis by (simp add: BL H2e)
  qed
  have lkF2: "elookup ?F2 4 = Some (tsubst \<theta>\<^sub>2 AL \<rightarrow> TEnv (\<lbrace>5 : tsubst \<theta>\<^sub>2 A5\<rbrace> ?W))"
  proof -
    have "elookup ?F2 4 = Some (tsubst \<theta>\<^sub>2 (AL \<rightarrow> BL))" using v\<theta>2 vS1 lk4 by (rule elookup_esubst_valid)
    then show ?thesis by (simp add: eBL)
  qed
  \<comment> \<open>The variables of the binding of \<open>y\<close> in \<open>\<rho>\<^sub>6\<theta>\<^sub>2\<close> are not quantified, neither by the second call
    nor by the closure of the type of \<open>z x\<close>.\<close>
  have ZBs: "Inl \<beta> \<notin> ftv Z6" if "elookup ?W 6 = Some Z6" and "\<beta> \<in> fset ?Bs" for Z6 \<beta>
  proof
    assume \<beta>Z: "Inl \<beta> \<in> ftv Z6"
    have "ftv Z6 \<subseteq> ftv_env ?W" using that(1) by (rule ftv_elookup_subset)
    also have "\<dots> \<subseteq> insert (Inr \<rho>\<^sub>6) (svar \<theta>\<^sub>2)" by (rule ftv_snd_svar)
    finally have "Inl \<beta> \<in> svar \<theta>\<^sub>2" using \<beta>Z by blast
    with Bs2 that(2) show False by blast
  qed
  have ZF: "ftv Z6 \<subseteq> ftv_env ?F2" if "elookup ?W 6 = Some Z6" for Z6
  proof -
    have "elookup (\<lbrace>5 : tsubst \<theta>\<^sub>2 A5\<rbrace> ?W) 6 = Some Z6" using that by simp
    then have "ftv Z6 \<subseteq> ftv_env (\<lbrace>5 : tsubst \<theta>\<^sub>2 A5\<rbrace> ?W)" by (rule ftv_elookup_subset)
    also have "\<dots> \<subseteq> ftv (tsubst \<theta>\<^sub>2 AL \<rightarrow> TEnv (\<lbrace>5 : tsubst \<theta>\<^sub>2 A5\<rbrace> ?W))" by simp
    also have "\<dots> \<subseteq> ftv_env ?F2" using lkF2 by (rule ftv_elookup_subset)
    finally show ?thesis .
  qed
  have use_z: "\<exists>Z6. elookup ?W 6 = Some Z6 \<and> Y = Z6"
    if tu: "sforall_set ?Bs ?F2 \<triangleright> Comp (Var 6) (App (Var 4) (Var x)) : Y" for x Y
  proof -
    from tu obtain Hx where tapp: "sforall_set ?Bs ?F2 \<triangleright> App (Var 4) (Var x) : TEnv Hx"
      and t6: "closure Hx (Ftv_env (sforall_set ?Bs ?F2)) \<triangleright> Var 6 : Y"
      by (auto elim: sdtyping_CompE)
    from tapp obtain Wx where t4: "sforall_set ?Bs ?F2 \<triangleright> Var 4 : Wx \<rightarrow> TEnv Hx"
      by (auto elim: sdtyping_AppE)
    obtain f where l4f: "elookup (esubst (qsubst (fset ?Bs) f) ?F2) 4 = Some (Wx \<rightarrow> TEnv Hx)"
      using t4 by (rule sforall_set_VarE)
    from l4f lkF2 have "TEnv Hx = TEnv (esubst (qsubst (fset ?Bs) f) (\<lbrace>5 : tsubst \<theta>\<^sub>2 A5\<rbrace> ?W))"
      by (simp add: elookup_esubst_tonly[OF snd_qsubst])
    then have Hx: "Hx = esubst (qsubst (fset ?Bs) f) (\<lbrace>5 : tsubst \<theta>\<^sub>2 A5\<rbrace> ?W)" by simp
    have l6x: "elookup Hx 6 = map_option (tsubst (qsubst (fset ?Bs) f)) (elookup ?W 6)"
      by (simp add: Hx elookup_esubst_tonly[OF snd_qsubst])
    let ?Fx = "Ftv_env (sforall_set ?Bs ?F2)"
    obtain g where l6g: "elookup (esubst (qsubst (fset (Abs_fset (clos_vars Hx ?Fx))) g) Hx) 6 = Some Y"
      using t6[unfolded closure_sforall_set] by (rule sforall_set_VarE)
    then have "map_option (tsubst (qsubst (fset (Abs_fset (clos_vars Hx ?Fx))) g))
        (map_option (tsubst (qsubst (fset ?Bs) f)) (elookup ?W 6)) = Some Y"
      by (simp only: elookup_esubst_tonly[OF snd_qsubst] l6x)
    then obtain Z6 where Z6: "elookup ?W 6 = Some Z6"
      and Y: "Y = tsubst (qsubst (fset (Abs_fset (clos_vars Hx ?Fx))) g) (tsubst (qsubst (fset ?Bs) f) Z6)"
      by (cases "elookup ?W 6") auto
    have i1: "tsubst (qsubst (fset ?Bs) f) Z6 = Z6"
      by (rule tsubst_qsubst_idle) (use ZBs[OF Z6] in blast)
    have i2: "tsubst (qsubst (fset (Abs_fset (clos_vars Hx ?Fx))) g) Z6 = Z6"
    proof (rule tsubst_qsubst_idle, intro ballI notI)
      fix b
      assume bQ: "b \<in> fset (Abs_fset (clos_vars Hx ?Fx))" and bZ: "Inl b \<in> ftv Z6"
      have "b \<in> clos_vars Hx ?Fx" using bQ by (simp add: Abs_fset_inverse)
      then have bF: "b \<notin> ?Fx" by (simp add: clos_vars_def)
      have "Inl b \<in> ftv_env ?F2" using ZF[OF Z6] bZ by blast
      moreover have "b \<notin> fset ?Bs" using ZBs[OF Z6] bZ by blast
      ultimately have "b \<in> ?Fx" by (simp add: Ftv_sforall_set)
      with bF show False by blast
    qed
    from Z6 Y i1 i2 show ?thesis by simp
  qed
  obtain Z1 where Z1: "elookup ?W 6 = Some Z1" and y1: "Z \<rightarrow> tsubst \<theta>\<^sub>2 (tsubst \<theta>\<^sub>1 B) = Z1"
    using use_z[OF u1] by blast
  obtain Z2 where Z2: "elookup ?W 6 = Some Z2" and y2: "Z = Z2"
    using use_z[OF u2] by blast
  from Z1 Z2 y1 y2 have "Z \<rightarrow> tsubst \<theta>\<^sub>2 (tsubst \<theta>\<^sub>1 B) = Z" by simp
  with fun_neq_self show False by blast
qed

text \<open>Every run of infer on \<open>Q'\<close> fails: the five \<open>\<lambda>\<close>'s bind \<open>e\<close>, \<open>e\<^sub>1\<close>, \<open>e\<^sub>2\<close>, \<open>a\<close> and \<open>z\<close>
  (the context \<open>\<rho>\<^sub>0\<close> has no bindings and \<open>PVar(\<rho>\<^sub>0) = \<emptyset>\<close>), and then the body fails.\<close>

theorem np_infer_fails:
  assumes run: "infer {||} (Env fmempty np_rho0) np_Q (TVar 0) V r"
    and inv: "infer_inv {||} (Env fmempty np_rho0) (TVar 0) V"
  shows "r = None"
proof (rule ccontr)
  assume "r \<noteq> None"
  then obtain \<theta> V' where "r = Some (\<theta>, V')" by auto
  with run have r0: "infer {||} (Env fmempty np_rho0) (Lam 0 (Lam 1 (Lam 2 (Lam 3 (Lam 4 np_body))))) (TVar 0) V
      (Some (\<theta>, V'))"
    by (simp only: np_Q_def)
  have d0: "edom (Env fmempty np_rho0) = {||}" by simp
  have p0: "pvar (erow (Env fmempty np_rho0)) = {||}" by (simp add: np_rho0_def)
  have n0: "(0::var) |\<notin>| {||}" by simp
  obtain E1 C1 W1 \<theta>1 W1' where s1: "infer {||} E1 (Lam 1 (Lam 2 (Lam 3 (Lam 4 np_body)))) C1 W1 (Some (\<theta>1, W1'))"
    and i1: "infer_inv {||} E1 C1 W1" and d1: "edom E1 = {|0|}" and p1: "pvar (erow E1) = {|0|}"
    by (rule np_lam_step[OF r0 inv d0 p0 n0 n0])
  have n1: "(1::var) |\<notin>| {|0|}" by simp
  obtain E2 C2 W2 \<theta>2 W2' where s2: "infer {||} E2 (Lam 2 (Lam 3 (Lam 4 np_body))) C2 W2 (Some (\<theta>2, W2'))"
    and i2: "infer_inv {||} E2 C2 W2" and d2: "edom E2 = {|1, 0|}" and p2: "pvar (erow E2) = {|1, 0|}"
    by (rule np_lam_step[OF s1 i1 d1 p1 n1 n1])
  have n2: "(2::var) |\<notin>| {|1, 0|}" by simp
  obtain E3 C3 W3 \<theta>3 W3' where s3: "infer {||} E3 (Lam 3 (Lam 4 np_body)) C3 W3 (Some (\<theta>3, W3'))"
    and i3: "infer_inv {||} E3 C3 W3" and d3: "edom E3 = {|2, 1, 0|}" and p3: "pvar (erow E3) = {|2, 1, 0|}"
    by (rule np_lam_step[OF s2 i2 d2 p2 n2 n2])
  have n3: "(3::var) |\<notin>| {|2, 1, 0|}" by simp
  obtain E4 C4 W4 \<theta>4 W4' where s4: "infer {||} E4 (Lam 4 np_body) C4 W4 (Some (\<theta>4, W4'))"
    and i4: "infer_inv {||} E4 C4 W4" and d4: "edom E4 = {|3, 2, 1, 0|}" and p4: "pvar (erow E4) = {|3, 2, 1, 0|}"
    by (rule np_lam_step[OF s3 i3 d3 p3 n3 n3])
  have n4: "(4::var) |\<notin>| {|3, 2, 1, 0|}" by simp
  obtain E5 C5 W5 \<theta>5 W5' where s5: "infer {||} E5 np_body C5 W5 (Some (\<theta>5, W5'))"
    and i5: "infer_inv {||} E5 C5 W5" and d5: "edom E5 = {|4, 3, 2, 1, 0|}"
    by (rule np_lam_step[OF s4 i4 d4 p4 n4 n4])
  show False by (rule np_body_fails[OF s5 i5]) (simp_all add: d5)
qed

text \<open>So Theorem 9 fails for \<open>Q'\<close> and the empty context \<open>\<rho>\<^sub>0\<close> with no quantified type variables:
  the assumptions of Definition 25 hold (for example with the used set \<open>{\<alpha>, \<rho>\<^sub>0}\<close>), there is a
  typing, and for every used set that satisfies the assumptions there is a run (Theorem 6) and
  every run fails.  Moreover no typing of \<open>Q'\<close> is principal (\<open>np_no_principal\<close>).  Compare
  \<open>Theorem_9_fails\<close> (note G39), whose context binds a variable and has a quantified type
  variable, and \<open>Theorem_9_fails_let\<close>.\<close>

theorem Theorem_9_fails_np:
  defines "\<tau> \<equiv> np_sub (TVar 10 \<rightarrow> np_A1 \<rightarrow> np_A2 \<rightarrow> TVar 13 \<rightarrow> TVar 14 \<rightarrow> TVar 22) np_E0"
  shows "infer_inv {||} (Env fmempty np_rho0) (TVar 0) {|Inl 0, Inr np_rho0|}"
    and "valid_subst \<tau>" and "\<forall>\<beta> \<in> fset {||}. Inl \<beta> \<notin> svar \<tau>"
    and "ssubst_env \<tau> (sforall_set {||} (Env fmempty np_rho0)) \<triangleright> np_Q : tsubst \<tau> (TVar 0)"
    and "infer_inv {||} (Env fmempty np_rho0) (TVar 0) V \<Longrightarrow>
      \<exists>r. infer {||} (Env fmempty np_rho0) np_Q (TVar 0) V r"
    and "infer_inv {||} (Env fmempty np_rho0) (TVar 0) V \<Longrightarrow>
      infer {||} (Env fmempty np_rho0) np_Q (TVar 0) V r \<Longrightarrow> r = None"
proof -
  show "infer_inv {||} (Env fmempty np_rho0) (TVar 0) {|Inl 0, Inr np_rho0|}"
    by (simp add: infer_inv_def np_rho0_def)
  show "valid_subst \<tau>" unfolding \<tau>_def by (rule np_typing_A(1))
  show "\<forall>\<beta> \<in> fset {||}. Inl \<beta> \<notin> svar \<tau>" by simp
  show "ssubst_env \<tau> (sforall_set {||} (Env fmempty np_rho0)) \<triangleright> np_Q : tsubst \<tau> (TVar 0)"
    unfolding \<tau>_def by (rule np_typing_A(2))
  show "\<exists>r. infer {||} (Env fmempty np_rho0) np_Q (TVar 0) V r"
    if "infer_inv {||} (Env fmempty np_rho0) (TVar 0) V" using that by (rule Theorem_6)
  show "r = None" if "infer_inv {||} (Env fmempty np_rho0) (TVar 0) V"
    and "infer {||} (Env fmempty np_rho0) np_Q (TVar 0) V r"
    using that(2,1) by (rule np_infer_fails)
qed

text \<open>An instance: the first claim of Theorem 9 (infer terminates successfully) does not hold even
  for the empty context \<open>\<rho>\<^sub>0\<close> with no quantified type variables (in the form of
  \<open>Theorem_9_false\<close>).  The witness \<open>Q'\<close> is a closed term; this is not stated formally.\<close>

corollary Theorem_9_false_np:
  "\<not> (\<forall>M A V \<tau>. infer_inv {||} (Env fmempty np_rho0) A V \<longrightarrow> valid_subst \<tau> \<longrightarrow>
      ssubst_env \<tau> (sforall_set {||} (Env fmempty np_rho0)) \<triangleright> M : tsubst \<tau> A \<longrightarrow>
      (\<exists>\<theta> V'. infer {||} (Env fmempty np_rho0) M A V (Some (\<theta>, V'))))"
proof
  assume H: "\<forall>M A V \<tau>. infer_inv {||} (Env fmempty np_rho0) A V \<longrightarrow> valid_subst \<tau> \<longrightarrow>
      ssubst_env \<tau> (sforall_set {||} (Env fmempty np_rho0)) \<triangleright> M : tsubst \<tau> A \<longrightarrow>
      (\<exists>\<theta> V'. infer {||} (Env fmempty np_rho0) M A V (Some (\<theta>, V')))"
  from H[rule_format, OF Theorem_9_fails_np(1) Theorem_9_fails_np(2) Theorem_9_fails_np(4)]
  obtain \<theta> V' where "infer {||} (Env fmempty np_rho0) np_Q (TVar 0) {|Inl 0, Inr np_rho0|} (Some (\<theta>, V'))"
    by blast
  then have "Some (\<theta>, V') = None" by (rule Theorem_9_fails_np(6)[OF Theorem_9_fails_np(1)])
  then show False by simp
qed

text \<open>Theorem 10 fails for \<open>Q'\<close> too (\<^verbatim>\<open>PRINCIPAL_TYPING.md\<close>, section 3.3).  The \<open>\<turnstile>\<close>-context
  \<open>\<Gamma> = \<rho>\<^sub>0\<close> is the environment polytype without bindings \<open>dist(\<forall>\<emptyset>.\<rho>\<^sub>0)\<close>, so \<open>\<Gamma>\<tau> \<turnstile> Q' : \<alpha>\<tau>\<close> by
  Lemma 4, \<open>collect(\<Gamma>)\<close> is \<open>\<forall>\<emptyset>.\<rho>\<^sub>0\<close>, and the call of Theorem 10 for this \<open>\<Gamma>\<close> is the call of
  Theorem 9 above, which fails.  Compare \<open>Theorem_10_fails\<close> (note G40).\<close>

theorem Theorem_10_fails_np:
  defines "\<tau> \<equiv> np_sub (TVar 10 \<rightarrow> np_A1 \<rightarrow> np_A2 \<rightarrow> TVar 13 \<rightarrow> TVar 14 \<rightarrow> TVar 22) np_E0"
  shows "epsubst \<tau> (EP fmempty np_rho0) \<turnstile> np_Q : ug (smono (tsubst \<tau> (TVar 0)))"
    and "qcollect (EP fmempty np_rho0) \<preceq>\<^sub>e sforall_set {||} (Env fmempty np_rho0)"
    and "sforall_set {||} (Env fmempty np_rho0) \<preceq>\<^sub>e qcollect (EP fmempty np_rho0)"
    and "infer_inv {||} (Env fmempty np_rho0) (TVar 0) V \<Longrightarrow>
      infer {||} (Env fmempty np_rho0) np_Q (TVar 0) V r \<Longrightarrow> r = None"
proof -
  have e: "epsubst \<tau> (EP fmempty np_rho0) = dist (smono_env (snd \<tau> np_rho0))"
    by (cases "snd \<tau> np_rho0") simp
  have "smono_env (snd \<tau> np_rho0) \<triangleright> np_Q : tsubst \<tau> (TVar 0)"
    using Theorem_9_fails_np(4) unfolding \<tau>_def by (simp only: ssubst_sforall_empty_var)
  then show "epsubst \<tau> (EP fmempty np_rho0) \<turnstile> np_Q : ug (smono (tsubst \<tau> (TVar 0)))"
    unfolding e by (rule Lemma_4)
  have c: "qcollect (EP fmempty np_rho0) = sforall_set {||} (Env fmempty np_rho0)" by simp
  show "qcollect (EP fmempty np_rho0) \<preceq>\<^sub>e sforall_set {||} (Env fmempty np_rho0)"
    and "sforall_set {||} (Env fmempty np_rho0) \<preceq>\<^sub>e qcollect (EP fmempty np_rho0)"
    unfolding c gen_inst_env_iff by simp_all
  show "r = None" if "infer_inv {||} (Env fmempty np_rho0) (TVar 0) V"
    and "infer {||} (Env fmempty np_rho0) np_Q (TVar 0) V r"
    using that(2,1) by (rule np_infer_fails)
qed

text \<open>An instance: the first claim of Theorem 10 does not hold even for the \<open>\<turnstile>\<close>-context \<open>\<rho>\<^sub>0\<close>
  without bindings (in the form of \<open>Theorem_10_false\<close>).\<close>

corollary Theorem_10_false_np:
  "\<not> (\<forall>M A V \<tau>. epsubst \<tau> (EP fmempty np_rho0) \<turnstile> M : ug (smono (tsubst \<tau> A)) \<longrightarrow>
      sforall_set {||} (Env fmempty np_rho0) \<preceq>\<^sub>e qcollect (EP fmempty np_rho0) \<longrightarrow>
      infer_inv {||} (Env fmempty np_rho0) A V \<longrightarrow> valid_subst \<tau> \<longrightarrow>
      (\<exists>\<theta> V'. infer {||} (Env fmempty np_rho0) M A V (Some (\<theta>, V'))))"
proof
  assume H: "\<forall>M A V \<tau>. epsubst \<tau> (EP fmempty np_rho0) \<turnstile> M : ug (smono (tsubst \<tau> A)) \<longrightarrow>
      sforall_set {||} (Env fmempty np_rho0) \<preceq>\<^sub>e qcollect (EP fmempty np_rho0) \<longrightarrow>
      infer_inv {||} (Env fmempty np_rho0) A V \<longrightarrow> valid_subst \<tau> \<longrightarrow>
      (\<exists>\<theta> V'. infer {||} (Env fmempty np_rho0) M A V (Some (\<theta>, V')))"
  from H[rule_format, OF Theorem_10_fails_np(1) Theorem_10_fails_np(3) Theorem_9_fails_np(1)
      Theorem_9_fails_np(2)]
  obtain \<theta> V' where "infer {||} (Env fmempty np_rho0) np_Q (TVar 0) {|Inl 0, Inr np_rho0|} (Some (\<theta>, V'))"
    by blast
  then have "Some (\<theta>, V') = None" by (rule Theorem_10_fails_np(4)[OF Theorem_9_fails_np(1)])
  then show False by simp
qed

end
