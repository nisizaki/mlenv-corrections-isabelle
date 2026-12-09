theory Polytypes
  imports LambdaEnv2_Base.Type_Subst
begin

section \<open>Types and polytypes of \<open>ML\<^sub>e\<^sub>n\<^sub>v\<close> with quantified environment type variables (Section 3.2, part 2)\<close>

text \<open>
  Definitions 5--15 of \<^verbatim>\<open>md/3-2-revised2.md\<close>: the revisions of part 1 (notes G10--G13) and notes
  H1--H4 of part 2, in which general polytypes also quantify environment type variables and
  environment polytypes may have a quantified tail.

  The monotypes of Definitions 5 and 6 are those of the base session (theory \<open>Types\<close>), as in
  part 1: general type variables are natural numbers, an environment type variable \<open>\<rho>\<close> is
  \<open>EVar X n\<close> with \<open>PVar(\<rho>) = X\<close>, and an environment monotype \<open>{x\<^sub>1:A\<^sub>1}\<cdots>{x\<^sub>n:A\<^sub>n}\<rho>\<close> is \<open>Env m \<rho>\<close>.
  Type substitutions on monotypes are those of the theory \<open>Type_Subst\<close>.

  As in part 1, a bound variable is written with a different constructor from a free one, so a
  substitution acts on the free variables only, never captures a variable, and the renaming of
  bound variables in Definition 11 is not needed.  Unlike part 1, the bound variables are
  named (a locally named representation), and \<open>sforall\<close> uses the quantified variables
  themselves as the names.
  \<^item> A bound general type variable is \<open>SBnd i\<close>, as in part 1.
  \<^item> An environment type variable occurs only as the tail of an environment type.  The tail of
    an environment scheme is \<open>TFree \<rho>\<close> (free) or \<open>TBnd \<rho>\<close> (bound).  A bound environment type
    variable is named by an environment type variable \<open>\<rho> = EVar X n\<close>, whose set \<open>X\<close> of
    prohibited variables is the \<open>PVar\<close> of the bound variable.  So the bound variables keep
    their \<open>PVar\<close> by construction (note H1).
  \<^item> An instantiation of the bound variables is a substitution \<open>\<phi>\<close>: the bound index \<open>i\<close>
    becomes \<open>fst \<phi> i\<close>, and the bound tail \<open>\<rho>\<close> becomes \<open>snd \<phi> \<rho>\<close>, whose bindings are added as
    for monotypes.  It is valid (\<open>valid_inst\<close>) if \<open>\<phi>\<close> satisfies the conditions of a type
    substitution without the finiteness of its domain; then \<open>[\<rho> := snd \<phi> \<rho>]\<close> respects
    \<open>PVar(\<rho>)\<close>.
  \<^item> An environment polytype has a free tail \<open>PFree \<rho>\<close> or a quantified tail \<open>PAll X\<close> (note H2):
    the quantifier of a quantified tail binds the tail only, so it needs no name, only its
    set \<open>X\<close> of prohibited variables.
  As in part 1, the names of the bound variables are part of the value: schemes that differ
  by an injective renaming of their bound variables that keeps \<open>PVar\<close> have the same instances
  (\<open>sinsts_srename\<close>).
\<close>

subsection \<open>Definitions 5 and 6: prohibited variables and monotypes\<close>

text \<open>As in part 1: \<open>pvar\<close> is \<open>PVar\<close>, and every finite set of term variables is \<open>PVar(\<rho>)\<close> for
  infinitely many \<open>\<rho>\<close>; the conditions on environment monotypes are \<open>valid_env\<close>.\<close>

lemmas Definition_5 = pvar.simps pvar_inverse_infinite

lemmas Definition_6 = valid_ty.simps valid_env_iff env_ext_commute

subsection \<open>Type schemes\<close>

text \<open>The tail of an environment scheme, and its environment type variable (free or bound).\<close>

datatype (plugins del: "quickcheck") stail = TFree evar | TBnd evar

primrec strow :: "stail \<Rightarrow> evar" where
  "strow (TFree \<rho>) = \<rho>"
| "strow (TBnd \<rho>) = \<rho>"

text \<open>\<open>sty\<close> are the schemes of general types and \<open>senv\<close> the schemes of environment types.\<close>

datatype (plugins del: "quickcheck") sty =
    SVar tvar
  | SBnd nat
  | SEnv senv
  | SFun sty sty
and senv = SE "(var, sty) fmap" stail

text \<open>The monotypes are the schemes without bound variables (\<open>smono\<close>); \<open>to_ty\<close> is the inverse
  on them.  Its value on a bound index (\<open>TVar 0\<close>) is arbitrary.\<close>

primrec smono :: "ty \<Rightarrow> sty" and smono_env :: "envty \<Rightarrow> senv" where
  "smono (TVar \<alpha>) = SVar \<alpha>"
| "smono (TEnv E) = SEnv (smono_env E)"
| "smono (A \<rightarrow> B) = SFun (smono A) (smono B)"
| "smono_env (Env m \<rho>) = SE (fmmap smono m) (TFree \<rho>)"

primrec to_ty :: "sty \<Rightarrow> ty" and to_env :: "senv \<Rightarrow> envty" where
  "to_ty (SVar \<alpha>) = TVar \<alpha>"
| "to_ty (SBnd i) = TVar 0"
| "to_ty (SEnv e) = TEnv (to_env e)"
| "to_ty (SFun s t) = to_ty s \<rightarrow> to_ty t"
| "to_env (SE m t) = Env (fmmap to_ty m) (strow t)"

lemma to_ty_smono [simp]: "to_ty (smono A) = A"
  and to_env_smono_env [simp]: "to_env (smono_env E) = E"
proof (induction A and E)
  case (Env m \<rho>)
  have "fmmap (to_ty \<circ> smono) m = m"
    by (rule fmap.map_ident_strong) (simp add: Env.IH)
  then show ?case by (simp add: fmap.map_comp)
qed simp_all

lemma smono_inject [simp]: "smono A = smono B \<longleftrightarrow> A = B"
  by (metis to_ty_smono)

lemma smono_env_inject [simp]: "smono_env E = smono_env E' \<longleftrightarrow> E = E'"
  by (metis to_env_smono_env)

lemma inj_smono: "inj smono"
  by (rule injI) simp

text \<open>The bound variables of a scheme (\<open>Btv\<close>), of both kinds: \<open>Inl i\<close> for the bound index \<open>i\<close>
  and \<open>Inr \<rho>\<close> for the bound tail \<open>\<rho>\<close>.\<close>

primrec stail_btv :: "stail \<Rightarrow> (tvar + evar) set" where
  "stail_btv (TFree \<rho>) = {}"
| "stail_btv (TBnd \<rho>) = {Inr \<rho>}"

primrec Btv :: "sty \<Rightarrow> (tvar + evar) set" and Btv_env :: "senv \<Rightarrow> (tvar + evar) set" where
  "Btv (SVar \<alpha>) = {}"
| "Btv (SBnd i) = {Inl i}"
| "Btv (SEnv e) = Btv_env e"
| "Btv (SFun s t) = Btv s \<union> Btv t"
| "Btv_env (SE m t) = stail_btv t \<union> \<Union> (fset (fmran (fmmap Btv m)))"

lemma Btv_env_SE [simp]: "Btv_env (SE m t) = stail_btv t \<union> (\<Union>s \<in> fmran' m. Btv s)"
  by (simp add: fmran'_alt_def)

declare Btv_env.simps [simp del]

lemma Btv_smono [simp]: "Btv (smono A) = {}"
  and Btv_env_smono [simp]: "Btv_env (smono_env E) = {}"
  by (induction A and E) (auto simp: fmran'_alt_def)

lemma smono_to_ty: "Btv \<sigma> = {} \<Longrightarrow> smono (to_ty \<sigma>) = \<sigma>"
  and smono_to_env: "Btv_env e = {} \<Longrightarrow> smono_env (to_env e) = e"
proof (induction \<sigma> and e)
  case (SE m t)
  have "fmmap (smono \<circ> to_ty) m = m"
  proof (rule fmap.map_ident_strong)
    fix s
    assume s: "s \<in> fmran' m"
    then have "Btv s = {}"
      using SE.prems by auto
    with s show "(smono \<circ> to_ty) s = s"
      using SE.IH by simp
  qed
  moreover have "t = TFree (strow t)"
    using SE.prems by (cases t) auto
  ultimately show ?case by (simp add: fmap.map_comp)
qed simp_all

lemma Btv_empty_iff: "Btv \<sigma> = {} \<longleftrightarrow> (\<exists>A. \<sigma> = smono A)"
  by (metis smono_to_ty Btv_smono)

lemma Btv_env_empty_iff: "Btv_env e = {} \<longleftrightarrow> (\<exists>E. e = smono_env E)"
  by (metis smono_to_env Btv_env_smono)

subsection \<open>Instantiation, and the quantifiers of Definition 7\<close>

text \<open>A valid instantiation: the conditions of a type substitution (Definition 11) without the
  finiteness of the domain.  An instantiation acts on bound variables, so it may map all of
  them.\<close>

definition valid_inst :: "subst \<Rightarrow> bool" where
  "valid_inst \<phi> \<longleftrightarrow> (\<forall>\<alpha>. valid_ty (fst \<phi> \<alpha>)) \<and>
     (\<forall>\<rho>. valid_env (snd \<phi> \<rho>) \<and> edom (snd \<phi> \<rho>) |\<inter>| pvar \<rho> = {||} \<and>
       pvar \<rho> |\<subseteq>| pvar (erow (snd \<phi> \<rho>)))"

lemma valid_instD:
  assumes "valid_inst \<phi>"
  shows "valid_ty (fst \<phi> \<alpha>)" and "valid_env (snd \<phi> \<rho>)"
    and "edom (snd \<phi> \<rho>) |\<inter>| pvar \<rho> = {||}" and "pvar \<rho> |\<subseteq>| pvar (erow (snd \<phi> \<rho>))"
  using assms by (simp_all add: valid_inst_def)

lemma valid_subst_inst: "valid_subst \<theta> \<Longrightarrow> valid_inst \<theta>"
  by (simp add: valid_inst_def valid_substD)

lemma valid_inst_id [simp]: "valid_inst id_subst"
  by (rule valid_subst_inst) simp

text \<open>The environment monotype that replaces a tail under an instantiation: a free tail stays,
  and a bound tail \<open>\<rho>\<close> becomes \<open>snd \<phi> \<rho>\<close>.  \<open>sinst \<phi> \<sigma>\<close> instantiates every bound variable of \<open>\<sigma>\<close>;
  its values are the instances \<open>A[\<nu>\<^sub>1 := A\<^sub>1, \<dots>, \<nu>\<^sub>n := A\<^sub>n]\<close> of \<open>\<forall>\<nu>\<^sub>1\<dots>\<forall>\<nu>\<^sub>n.A\<close>.\<close>

primrec tinst :: "subst \<Rightarrow> stail \<Rightarrow> envty" where
  "tinst \<phi> (TFree \<rho>) = Env fmempty \<rho>"
| "tinst \<phi> (TBnd \<rho>) = snd \<phi> \<rho>"

primrec sinst :: "subst \<Rightarrow> sty \<Rightarrow> ty" and sinst_env :: "subst \<Rightarrow> senv \<Rightarrow> envty" where
  "sinst \<phi> (SVar \<alpha>) = TVar \<alpha>"
| "sinst \<phi> (SBnd i) = fst \<phi> i"
| "sinst \<phi> (SEnv e) = TEnv (sinst_env \<phi> e)"
| "sinst \<phi> (SFun s t) = sinst \<phi> s \<rightarrow> sinst \<phi> t"
| "sinst_env \<phi> (SE m t) = Env (fmmap (sinst \<phi>) m ++\<^sub>f ebinds (tinst \<phi> t)) (erow (tinst \<phi> t))"

lemma sinst_env_TFree [simp]: "sinst_env \<phi> (SE m (TFree \<rho>)) = Env (fmmap (sinst \<phi>) m) \<rho>"
  by simp

lemma sinst_smono [simp]: "sinst \<phi> (smono A) = A"
  and sinst_env_smono [simp]: "sinst_env \<phi> (smono_env E) = E"
proof (induction A and E)
  case (Env m \<rho>)
  have "fmmap (sinst \<phi> \<circ> smono) m = m"
    by (rule fmap.map_ident_strong) (simp add: Env.IH)
  then show ?case by (simp add: fmap.map_comp)
qed simp_all

text \<open>An instance depends only on the images of the bound variables.\<close>

lemma sinst_cong: "(\<And>v. v \<in> Btv \<sigma> \<Longrightarrow> vimg \<phi> v = vimg \<psi> v) \<Longrightarrow> sinst \<phi> \<sigma> = sinst \<psi> \<sigma>"
  and sinst_env_cong: "(\<And>v. v \<in> Btv_env e \<Longrightarrow> vimg \<phi> v = vimg \<psi> v) \<Longrightarrow> sinst_env \<phi> e = sinst_env \<psi> e"
proof (induction \<sigma> and e)
  case (SBnd i)
  then show ?case by (simp add: vimg_def)
next
  case (SE m t)
  have "fmmap (sinst \<phi>) m = fmmap (sinst \<psi>) m"
  proof (rule fmap.map_cong0)
    fix s
    assume s: "s \<in> fmran' m"
    then have "\<And>v. v \<in> Btv s \<Longrightarrow> vimg \<phi> v = vimg \<psi> v"
      using SE.prems by auto
    with s show "sinst \<phi> s = sinst \<psi> s"
      using SE.IH by blast
  qed
  moreover have "tinst \<phi> t = tinst \<psi> t"
  proof (cases t)
    case (TBnd \<rho>)
    have "vimg \<phi> (Inr \<rho>) = vimg \<psi> (Inr \<rho>)" by (rule SE.prems) (simp add: TBnd)
    then show ?thesis using TBnd by (simp add: vimg_def)
  qed simp
  ultimately show ?case by simp
qed simp_all

subsection \<open>Definitions 10 and 13: free type variables\<close>

text \<open>In part 2, \<open>Ftv\<close> is the extended set of free type variables of both kinds from Section 3.2
  on (note H3), as the set \<open>ftv\<close> of monotypes in the base session.  \<open>Etv\<close> (Definition 13) is
  its part of environment type variables.\<close>

primrec stail_ftv :: "stail \<Rightarrow> (tvar + evar) set" where
  "stail_ftv (TFree \<rho>) = {Inr \<rho>}"
| "stail_ftv (TBnd \<rho>) = {}"

primrec Ftv :: "sty \<Rightarrow> (tvar + evar) set" and Ftv_env :: "senv \<Rightarrow> (tvar + evar) set" where
  "Ftv (SVar \<alpha>) = {Inl \<alpha>}"
| "Ftv (SBnd i) = {}"
| "Ftv (SEnv e) = Ftv_env e"
| "Ftv (SFun s t) = Ftv s \<union> Ftv t"
| "Ftv_env (SE m t) = stail_ftv t \<union> \<Union> (fset (fmran (fmmap Ftv m)))"

lemma Ftv_env_SE [simp]: "Ftv_env (SE m t) = stail_ftv t \<union> (\<Union>s \<in> fmran' m. Ftv s)"
  by (simp add: fmran'_alt_def)

declare Ftv_env.simps [simp del]

definition Etv :: "sty \<Rightarrow> evar set" where
  "Etv \<sigma> = {\<rho>. Inr \<rho> \<in> Ftv \<sigma>}"

definition Etv_env :: "senv \<Rightarrow> evar set" where
  "Etv_env e = {\<rho>. Inr \<rho> \<in> Ftv_env e}"

lemma Ftv_smono [simp]: "Ftv (smono A) = ftv A"
  and Ftv_env_smono [simp]: "Ftv_env (smono_env E) = ftv_env E"
  by (induction A and E) (auto simp: fmran'_alt_def)

lemma finite_stail_ftv [simp]: "finite (stail_ftv t)" and finite_stail_btv [simp]: "finite (stail_btv t)"
  by (cases t; simp)+

lemma finite_Ftv [simp]: "finite (Ftv \<sigma>)" and finite_Ftv_env [simp]: "finite (Ftv_env e)"
  by (induction \<sigma> and e) (auto simp: fmran'_alt_def)

lemma finite_Btv [simp]: "finite (Btv \<sigma>)" and finite_Btv_env [simp]: "finite (Btv_env e)"
  by (induction \<sigma> and e) (auto simp: fmran'_alt_def)

subsection \<open>Validity\<close>

text \<open>A scheme is valid if every environment scheme in it satisfies the conditions of
  Definitions 6 and 8: \<open>{x\<^sub>1, \<dots>, x\<^sub>n} \<subseteq> PVar(\<rho>)\<close> for its tail \<open>\<rho>\<close>, free or bound.\<close>

primrec valid_sty :: "sty \<Rightarrow> bool" and valid_senv :: "senv \<Rightarrow> bool" where
  "valid_sty (SVar \<alpha>) = True"
| "valid_sty (SBnd i) = True"
| "valid_sty (SEnv e) = valid_senv e"
| "valid_sty (SFun s t) = (valid_sty s \<and> valid_sty t)"
| "valid_senv (SE m t) = (fmdom m |\<subseteq>| pvar (strow t) \<and> fmpred (\<lambda>_ b. b) (fmmap valid_sty m))"

lemma valid_senv_iff:
  "valid_senv (SE m t) \<longleftrightarrow> fmdom m |\<subseteq>| pvar (strow t) \<and> (\<forall>x s. fmlookup m x = Some s \<longrightarrow> valid_sty s)"
  by (auto simp: fmpred_iff)

declare valid_senv.simps [simp del]
declare valid_senv_iff [simp]

lemma valid_sty_smono [simp]: "valid_sty (smono A) \<longleftrightarrow> valid_ty A"
  and valid_senv_smono [simp]: "valid_senv (smono_env E) \<longleftrightarrow> valid_env E"
proof (induction A and E)
  case (Env m \<rho>)
  have iff: "valid_sty (smono A) \<longleftrightarrow> valid_ty A" if "fmlookup m x = Some A" for x A
    using Env.IH that by (auto simp: fmlookup_ran'_iff)
  have "(\<forall>x s. fmlookup (fmmap smono m) x = Some s \<longrightarrow> valid_sty s) \<longleftrightarrow>
      (\<forall>x A. fmlookup m x = Some A \<longrightarrow> valid_ty A)"
    using iff by auto
  then show ?case by simp
qed simp_all

text \<open>Adding bindings to a valid environment monotype, for variables it may bind.\<close>

lemma valid_env_add:
  assumes "valid_env E" and "fmdom m |\<subseteq>| pvar (erow E)" and "\<And>x A. fmlookup m x = Some A \<Longrightarrow> valid_ty A"
  shows "valid_env (Env (m ++\<^sub>f ebinds E) (erow E))"
  using assms by (cases E) (auto split: if_splits)

lemma valid_env_edom_pvar: "valid_env E \<Longrightarrow> edom E |\<subseteq>| pvar (erow E)"
  by (cases E) simp

lemma valid_ty_elookup: "valid_env E \<Longrightarrow> elookup E x = Some A \<Longrightarrow> valid_ty A"
  by (cases E) auto

lemma valid_tinst: "valid_inst \<phi> \<Longrightarrow> valid_env (tinst \<phi> t)"
  by (cases t) (simp_all add: valid_instD)

lemma pvar_tinst: "valid_inst \<phi> \<Longrightarrow> pvar (strow t) |\<subseteq>| pvar (erow (tinst \<phi> t))"
  by (cases t) (simp_all add: valid_instD)

lemma valid_sinst: "valid_sty \<sigma> \<Longrightarrow> valid_inst \<phi> \<Longrightarrow> valid_ty (sinst \<phi> \<sigma>)"
  and valid_sinst_env: "valid_senv e \<Longrightarrow> valid_inst \<phi> \<Longrightarrow> valid_env (sinst_env \<phi> e)"
proof (induction \<sigma> and e)
  case (SBnd i)
  then show ?case by (simp add: valid_instD)
next
  case (SE m t)
  have "valid_env (Env (fmmap (sinst \<phi>) m ++\<^sub>f ebinds (tinst \<phi> t)) (erow (tinst \<phi> t)))"
  proof (rule valid_env_add)
    show "valid_env (tinst \<phi> t)" using SE.prems(2) by (rule valid_tinst)
    show "fmdom (fmmap (sinst \<phi>) m) |\<subseteq>| pvar (erow (tinst \<phi> t))"
      using SE.prems pvar_tinst[OF SE.prems(2), of t] by auto
    show "valid_ty A" if "fmlookup (fmmap (sinst \<phi>) m) x = Some A" for x A
      using that SE.IH SE.prems by (auto intro: fmranI simp: fmran'_alt_def)
  qed
  then show ?case by simp
qed simp_all

subsection \<open>Definition 8: environment polytypes\<close>

text \<open>An environment polytype \<open>{x\<^sub>1:\<sigma>\<^sub>1}\<cdots>{x\<^sub>n:\<sigma>\<^sub>n}T\<close> is \<open>EP m T\<close> with a finite map \<open>m\<close> from term
  variables to schemes; each binding has its own quantifiers, as in part 1.  The tail \<open>T\<close> is a
  free environment type variable \<open>PFree \<rho>\<close> or a quantified tail \<open>PAll X\<close> (note H2).  The
  quantified tail \<open>{x\<^sub>1:\<sigma>\<^sub>1}\<cdots>{x\<^sub>n:\<sigma>\<^sub>n}\<forall>\<rho>\<close> with \<open>PVar(\<rho>) = X\<close> stands for an arbitrary rest of the
  environment: its instances may bind more variables (not in \<open>X\<close>).  Its quantifier binds the
  tail only, so it is written without a name.\<close>

datatype (plugins del: "quickcheck") eptail = PFree evar | PAll "var fset"

primrec eptpvar :: "eptail \<Rightarrow> var fset" where
  "eptpvar (PFree \<rho>) = pvar \<rho>"
| "eptpvar (PAll X) = X"

primrec eptail_ftv :: "eptail \<Rightarrow> (tvar + evar) set" where
  "eptail_ftv (PFree \<rho>) = {Inr \<rho>}"
| "eptail_ftv (PAll X) = {}"

datatype (plugins del: "quickcheck") envpoly = EP "(var, sty) fmap" eptail

primrec epdom :: "envpoly \<Rightarrow> var fset" where
  "epdom (EP m T) = fmdom m"

primrec eptl :: "envpoly \<Rightarrow> eptail" where
  "eptl (EP m T) = T"

primrec eplookup :: "envpoly \<Rightarrow> var \<Rightarrow> sty option" where
  "eplookup (EP m T) = fmlookup m"

primrec epbinds :: "envpoly \<Rightarrow> (var, sty) fmap" where
  "epbinds (EP m T) = m"

primrec ep_ext :: "var \<Rightarrow> sty \<Rightarrow> envpoly \<Rightarrow> envpoly"  ("\<lblot>_ : _\<rblot> _" [0, 0, 91] 91) where
  "\<lblot>x : \<sigma>\<rblot> (EP m T) = EP (fmupd x \<sigma> m) T"

lemma epdom_ext [simp]: "epdom (\<lblot>x : \<sigma>\<rblot> \<Gamma>) = finsert x (epdom \<Gamma>)"
  by (cases \<Gamma>) simp

lemma eptl_ext [simp]: "eptl (\<lblot>x : \<sigma>\<rblot> \<Gamma>) = eptl \<Gamma>"
  by (cases \<Gamma>) simp

lemma eplookup_ext [simp]: "eplookup (\<lblot>x : \<sigma>\<rblot> \<Gamma>) y = (if x = y then Some \<sigma> else eplookup \<Gamma> y)"
  by (cases \<Gamma>) simp

lemma ep_eqI: "eptl \<Gamma> = eptl \<Gamma>' \<Longrightarrow> (\<And>x. eplookup \<Gamma> x = eplookup \<Gamma>' x) \<Longrightarrow> \<Gamma> = \<Gamma>'"
  by (cases \<Gamma>; cases \<Gamma>') (auto intro: fmap_ext)

lemma ep_ext_commute: "x \<noteq> y \<Longrightarrow> \<lblot>x : \<sigma>\<rblot> \<lblot>y : \<tau>\<rblot> \<Gamma> = \<lblot>y : \<tau>\<rblot> \<lblot>x : \<sigma>\<rblot> \<Gamma>"
  by (cases \<Gamma>) (simp add: fmupd_reorder_neq)

primrec valid_ep :: "envpoly \<Rightarrow> bool" where
  "valid_ep (EP m T) \<longleftrightarrow> fmdom m |\<subseteq>| eptpvar T \<and> (\<forall>x s. fmlookup m x = Some s \<longrightarrow> valid_sty s)"

primrec Ftv_ep :: "envpoly \<Rightarrow> (tvar + evar) set" where
  "Ftv_ep (EP m T) = eptail_ftv T \<union> \<Union> (fset (fmran (fmmap Ftv m)))"

lemma Ftv_ep_EP [simp]: "Ftv_ep (EP m T) = eptail_ftv T \<union> (\<Union>s \<in> fmran' m. Ftv s)"
  by (simp add: fmran'_alt_def)

declare Ftv_ep.simps [simp del]

lemma finite_eptail_ftv [simp]: "finite (eptail_ftv T)"
  by (cases T) simp_all

lemma finite_Ftv_ep [simp]: "finite (Ftv_ep \<Gamma>)"
  by (cases \<Gamma>) (auto simp: fmran'_alt_def)

definition Etv_ep :: "envpoly \<Rightarrow> evar set" where
  "Etv_ep \<Gamma> = {\<rho>. Inr \<rho> \<in> Ftv_ep \<Gamma>}"

lemma valid_ep_ext:
  assumes "x |\<notin>| epdom \<Gamma>"
  shows "valid_ep (\<lblot>x : \<sigma>\<rblot> \<Gamma>) \<longleftrightarrow> x |\<in>| eptpvar (eptl \<Gamma>) \<and> valid_sty \<sigma> \<and> valid_ep \<Gamma>"
  using assms by (cases \<Gamma>) (auto simp: fmdom_notD split: if_splits)

lemma Ftv_ep_ext:
  assumes "x |\<notin>| epdom \<Gamma>"
  shows "Ftv_ep (\<lblot>x : \<sigma>\<rblot> \<Gamma>) = Ftv \<sigma> \<union> Ftv_ep \<Gamma>"
  using assms by (cases \<Gamma>) (auto simp: fmran'_alt_def fmmap_fmupd fmran_fmupd_new fmdom_notD)

text \<open>An environment monotype is an environment polytype whose bindings are monotypes and whose
  tail is free.\<close>

definition ep_mono :: "envty \<Rightarrow> envpoly" where
  "ep_mono E = EP (fmmap smono (ebinds E)) (PFree (erow E))"

lemma ep_mono_Env [simp]: "ep_mono (Env m \<rho>) = EP (fmmap smono m) (PFree \<rho>)"
  by (simp add: ep_mono_def)

lemma valid_ep_mono [simp]: "valid_ep (ep_mono E) \<longleftrightarrow> valid_env E"
proof (cases E)
  case (Env m \<rho>)
  have "valid_ty A"
    if H: "\<forall>x s. fmlookup (fmmap smono m) x = Some s \<longrightarrow> valid_sty s" and "fmlookup m x = Some A"
    for x A
    using H[rule_format, of x "smono A"] that by simp
  then have "(\<forall>x s. fmlookup (fmmap smono m) x = Some s \<longrightarrow> valid_sty s) \<longleftrightarrow>
      (\<forall>x A. fmlookup m x = Some A \<longrightarrow> valid_ty A)"
    by auto
  then show ?thesis using Env by simp
qed

lemma Ftv_ep_mono [simp]: "Ftv_ep (ep_mono E) = ftv_env E"
  by (cases E) (auto simp: fmran'_alt_def)

lemma ep_mono_inject [simp]: "ep_mono E = ep_mono E' \<longleftrightarrow> E = E'"
proof
  assume eq: "ep_mono E = ep_mono E'"
  obtain m \<rho> m' \<rho>' where E: "E = Env m \<rho>" and E': "E' = Env m' \<rho>'"
    by (cases E; cases E')
  from eq E E' have "fmmap smono m = fmmap smono m'" and "\<rho> = \<rho>'" by simp_all
  moreover from this(1) have "m = m'"
    using fmap.inj_map[OF inj_smono] by (auto dest: injD)
  ultimately show "E = E'" using E E' by simp
qed simp

lemmas Definition_8 = envpoly.inject eptail.inject valid_ep.simps ep_ext_commute

subsection \<open>Definition 7: general polytypes\<close>

text \<open>A general polytype \<open>\<forall>\<nu>\<^sub>1\<dots>\<forall>\<nu>\<^sub>n.A\<close>, where each \<open>\<nu>\<^sub>i\<close> is a general type variable or an
  environment type variable (note H1), is a scheme.  \<open>sclose_map g h \<sigma>\<close> turns every free general
  type variable \<open>\<beta>\<close> with \<open>g \<beta> = Some i\<close> into the bound index \<open>i\<close>, and every free tail \<open>\<rho>\<close> with
  \<open>h \<rho> = Some \<rho>'\<close> into the bound tail \<open>\<rho>'\<close>.  For a valid result, \<open>\<rho>'\<close> must have the prohibited
  variables of \<open>\<rho>\<close> (\<open>pvar_keep h\<close>).\<close>

primrec sclose_tail :: "(evar \<rightharpoonup> evar) \<Rightarrow> stail \<Rightarrow> stail" where
  "sclose_tail h (TFree \<rho>) = (case h \<rho> of Some \<rho>' \<Rightarrow> TBnd \<rho>' | None \<Rightarrow> TFree \<rho>)"
| "sclose_tail h (TBnd \<rho>) = TBnd \<rho>"

primrec sclose_map :: "(tvar \<rightharpoonup> nat) \<Rightarrow> (evar \<rightharpoonup> evar) \<Rightarrow> sty \<Rightarrow> sty"
  and sclose_map_env :: "(tvar \<rightharpoonup> nat) \<Rightarrow> (evar \<rightharpoonup> evar) \<Rightarrow> senv \<Rightarrow> senv" where
  "sclose_map g h (SVar \<beta>) = (case g \<beta> of Some i \<Rightarrow> SBnd i | None \<Rightarrow> SVar \<beta>)"
| "sclose_map g h (SBnd j) = SBnd j"
| "sclose_map g h (SEnv e) = SEnv (sclose_map_env g h e)"
| "sclose_map g h (SFun s t) = SFun (sclose_map g h s) (sclose_map g h t)"
| "sclose_map_env g h (SE m t) = SE (fmmap (sclose_map g h) m) (sclose_tail h t)"

definition pvar_keep :: "(evar \<rightharpoonup> evar) \<Rightarrow> bool" where
  "pvar_keep h \<longleftrightarrow> (\<forall>\<rho> \<rho>'. h \<rho> = Some \<rho>' \<longrightarrow> pvar \<rho>' = pvar \<rho>)"

text \<open>The substitution of the images under \<open>\<phi>\<close> of the new bound variables for the variables
  that \<open>g\<close> and \<open>h\<close> close.\<close>

definition map_subst :: "(tvar \<rightharpoonup> nat) \<Rightarrow> (evar \<rightharpoonup> evar) \<Rightarrow> subst \<Rightarrow> subst" where
  "map_subst g h \<phi> = (\<lambda>\<beta>. case g \<beta> of Some i \<Rightarrow> fst \<phi> i | None \<Rightarrow> TVar \<beta>,
     \<lambda>\<rho>. case h \<rho> of Some \<rho>' \<Rightarrow> snd \<phi> \<rho>' | None \<Rightarrow> Env fmempty \<rho>)"

lemma map_subst_simps [simp]:
  "fst (map_subst g h \<phi>) \<beta> = (case g \<beta> of Some i \<Rightarrow> fst \<phi> i | None \<Rightarrow> TVar \<beta>)"
  "snd (map_subst g h \<phi>) \<rho> = (case h \<rho> of Some \<rho>' \<Rightarrow> snd \<phi> \<rho>' | None \<Rightarrow> Env fmempty \<rho>)"
  by (simp_all add: map_subst_def)

lemma sinst_sclose_map: "sinst \<phi> (sclose_map g h (smono A)) = tsubst (map_subst g h \<phi>) A"
  and sinst_env_sclose_map:
    "sinst_env \<phi> (sclose_map_env g h (smono_env E)) = esubst (map_subst g h \<phi>) E"
proof (induction A and E)
  case (TVar \<beta>)
  then show ?case by (simp split: option.split)
next
  case (Env m \<rho>)
  have "fmmap (\<lambda>A. sinst \<phi> (sclose_map g h (smono A))) m = fmmap (tsubst (map_subst g h \<phi>)) m"
    by (rule fmap.map_cong0) (simp add: Env.IH)
  then show ?case by (simp add: fmap.map_comp o_def split: option.split)
qed simp_all

text \<open>The quantification of a set of variables of both kinds, with the variables themselves as
  the names of the bound variables: \<open>sgen S \<sigma>\<close>.  On monotypes it needs no renaming, and its
  instances are the images under the positive restriction of \<open>\<phi>\<close> to \<open>S\<close> (Definition 15).
  \<open>\<forall>\<nu>\<^sub>1\<dots>\<forall>\<nu>\<^sub>n.A\<close> of Definition 7 is \<open>sforall [\<nu>\<^sub>1, \<dots>, \<nu>\<^sub>n] A\<close>.  On a scheme with bound variables,
  \<open>sgen S\<close> would merge a closed variable with a bound variable of the same name; it is used on
  monotypes only.\<close>

definition gen_tmap :: "(tvar + evar) set \<Rightarrow> tvar \<rightharpoonup> nat" where
  "gen_tmap S = (\<lambda>\<alpha>. if Inl \<alpha> \<in> S then Some \<alpha> else None)"

definition gen_emap :: "(tvar + evar) set \<Rightarrow> evar \<rightharpoonup> evar" where
  "gen_emap S = (\<lambda>\<rho>. if Inr \<rho> \<in> S then Some \<rho> else None)"

abbreviation sgen :: "(tvar + evar) set \<Rightarrow> sty \<Rightarrow> sty" where
  "sgen S \<equiv> sclose_map (gen_tmap S) (gen_emap S)"

abbreviation sgen_env :: "(tvar + evar) set \<Rightarrow> senv \<Rightarrow> senv" where
  "sgen_env S \<equiv> sclose_map_env (gen_tmap S) (gen_emap S)"

lemma pvar_keep_gen_emap [simp]: "pvar_keep (gen_emap S)"
  by (simp add: pvar_keep_def gen_emap_def)

lemma map_subst_gen: "map_subst (gen_tmap S) (gen_emap S) \<phi> = srestrict \<phi> S"
  by (simp add: map_subst_def srestrict_def gen_tmap_def gen_emap_def fun_eq_iff)

lemma sinst_sgen: "sinst \<phi> (sgen S (smono A)) = tsubst (srestrict \<phi> S) A"
  by (simp add: sinst_sclose_map map_subst_gen)

lemma sinst_env_sgen: "sinst_env \<phi> (sgen_env S (smono_env E)) = esubst (srestrict \<phi> S) E"
  by (simp add: sinst_env_sclose_map map_subst_gen)

definition sforall :: "(tvar + evar) list \<Rightarrow> ty \<Rightarrow> sty" where
  "sforall \<nu>s A = sgen (set \<nu>s) (smono A)"

lemma sinst_sforall: "sinst \<phi> (sforall \<nu>s A) = tsubst (srestrict \<phi> (set \<nu>s)) A"
  by (simp add: sforall_def sinst_sgen)

lemmas Definition_7 = sforall_def sinst.simps sinst_sforall

text \<open>Instantiating the bound variables in \<open>S\<close> only (for rules TypeInst and EnvInst of
  Definition 16): \<open>spinst \<phi> S \<sigma>\<close>.  The bound tail \<open>\<rho> \<in> S\<close> becomes the free tail of \<open>snd \<phi> \<rho>\<close>,
  whose bindings are added.\<close>

primrec tpbinds :: "subst \<Rightarrow> (tvar + evar) set \<Rightarrow> stail \<Rightarrow> envty" where
  "tpbinds \<phi> S (TFree \<rho>) = Env fmempty \<rho>"
| "tpbinds \<phi> S (TBnd \<rho>) = (if Inr \<rho> \<in> S then snd \<phi> \<rho> else Env fmempty \<rho>)"

primrec tptail :: "subst \<Rightarrow> (tvar + evar) set \<Rightarrow> stail \<Rightarrow> stail" where
  "tptail \<phi> S (TFree \<rho>) = TFree \<rho>"
| "tptail \<phi> S (TBnd \<rho>) = (if Inr \<rho> \<in> S then TFree (erow (snd \<phi> \<rho>)) else TBnd \<rho>)"

primrec spinst :: "subst \<Rightarrow> (tvar + evar) set \<Rightarrow> sty \<Rightarrow> sty"
  and spinst_env :: "subst \<Rightarrow> (tvar + evar) set \<Rightarrow> senv \<Rightarrow> senv" where
  "spinst \<phi> S (SVar \<alpha>) = SVar \<alpha>"
| "spinst \<phi> S (SBnd i) = (if Inl i \<in> S then smono (fst \<phi> i) else SBnd i)"
| "spinst \<phi> S (SEnv e) = SEnv (spinst_env \<phi> S e)"
| "spinst \<phi> S (SFun s t) = SFun (spinst \<phi> S s) (spinst \<phi> S t)"
| "spinst_env \<phi> S (SE m t) =
     SE (fmmap (spinst \<phi> S) m ++\<^sub>f fmmap smono (ebinds (tpbinds \<phi> S t))) (tptail \<phi> S t)"

text \<open>The instantiation that uses \<open>\<phi>\<close> on \<open>S\<close> and \<open>\<psi>\<close> elsewhere.\<close>

definition sover :: "subst \<Rightarrow> (tvar + evar) set \<Rightarrow> subst \<Rightarrow> subst" where
  "sover \<phi> S \<psi> = (\<lambda>i. if Inl i \<in> S then fst \<phi> i else fst \<psi> i, \<lambda>\<rho>. if Inr \<rho> \<in> S then snd \<phi> \<rho> else snd \<psi> \<rho>)"

lemma sover_simps [simp]:
  "fst (sover \<phi> S \<psi>) i = (if Inl i \<in> S then fst \<phi> i else fst \<psi> i)"
  "snd (sover \<phi> S \<psi>) \<rho> = (if Inr \<rho> \<in> S then snd \<phi> \<rho> else snd \<psi> \<rho>)"
  by (simp_all add: sover_def)

lemma valid_sover: "valid_inst \<phi> \<Longrightarrow> valid_inst \<psi> \<Longrightarrow> valid_inst (sover \<phi> S \<psi>)"
  by (simp add: valid_inst_def)

lemma sinst_spinst: "sinst \<psi> (spinst \<phi> S \<sigma>) = sinst (sover \<phi> S \<psi>) \<sigma>"
  and sinst_env_spinst: "sinst_env \<psi> (spinst_env \<phi> S e) = sinst_env (sover \<phi> S \<psi>) e"
proof (induction \<sigma> and e)
  case (SE m t)
  have "fmmap (\<lambda>s. sinst \<psi> (spinst \<phi> S s)) m = fmmap (sinst (sover \<phi> S \<psi>)) m"
    by (rule fmap.map_cong0) (simp add: SE.IH)
  then show ?case by (cases t) (simp_all add: fmap.map_comp o_def fmap.map_ident[unfolded id_def])
qed simp_all

lemma valid_spinst: "valid_sty \<sigma> \<Longrightarrow> valid_inst \<phi> \<Longrightarrow> valid_sty (spinst \<phi> S \<sigma>)"
  and valid_spinst_env: "valid_senv e \<Longrightarrow> valid_inst \<phi> \<Longrightarrow> valid_senv (spinst_env \<phi> S e)"
proof (induction \<sigma> and e)
  case (SE m t)
  have v: "valid_env (tpbinds \<phi> S t)"
    using SE.prems(2) by (cases t) (simp_all add: valid_instD)
  have p: "pvar (strow t) |\<subseteq>| pvar (strow (tptail \<phi> S t))"
    using SE.prems(2) by (cases t) (simp_all add: valid_instD)
  have b: "edom (tpbinds \<phi> S t) |\<subseteq>| pvar (strow (tptail \<phi> S t))"
  proof (cases t)
    case (TBnd \<rho>)
    then show ?thesis using valid_env_edom_pvar[OF valid_instD(2)[OF SE.prems(2), of \<rho>]] by simp
  qed simp
  have ms: "valid_sty (spinst \<phi> S s)" if "fmlookup m x = Some s" for x s
    using SE.IH[of s] SE.prems that by (auto intro: fmranI simp: fmran'_alt_def)
  have dom: "fmdom (fmmap (spinst \<phi> S) m ++\<^sub>f fmmap smono (ebinds (tpbinds \<phi> S t))) |\<subseteq>|
      pvar (strow (tptail \<phi> S t))"
    using SE.prems(1) p b by auto
  have vals: "valid_sty s"
    if "fmlookup (fmmap (spinst \<phi> S) m ++\<^sub>f fmmap smono (ebinds (tpbinds \<phi> S t))) x = Some s" for x s
  proof (cases "x |\<in>| edom (tpbinds \<phi> S t)")
    case True
    with that obtain A where "elookup (tpbinds \<phi> S t) x = Some A" and "s = smono A" by auto
    with v show ?thesis by (simp add: valid_ty_elookup)
  next
    case False
    with that obtain s' where "fmlookup m x = Some s'" and "s = spinst \<phi> S s'" by auto
    with ms show ?thesis by blast
  qed
  show ?case using dom vals by simp
qed (simp_all add: valid_instD)

subsection \<open>Definition 9: united polytypes\<close>

text \<open>As in part 1: an environment monotype is both a general monotype and an environment
  polytype, and \<open>ucanon\<close> maps its two representations to the environment polytype.  A general
  polytype with a bound tail, such as \<open>\<forall>\<rho>.\<rho>\<close>, is not an environment monotype and is kept.\<close>

datatype (plugins del: "quickcheck") upoly = UGen sty | UEnv envpoly

fun ucanon :: "upoly \<Rightarrow> upoly" where
  "ucanon (UGen (SEnv (SE m t))) =
     (if Btv_env (SE m t) = {} then UEnv (EP m (PFree (strow t))) else UGen (SEnv (SE m t)))"
| "ucanon (UGen \<sigma>) = UGen \<sigma>"
| "ucanon (UEnv \<Gamma>) = UEnv \<Gamma>"

lemma ucanon_idem [simp]: "ucanon (ucanon \<A>) = ucanon \<A>"
  by (induction \<A> rule: ucanon.induct) auto

lemma ucanon_smono_env [simp]: "ucanon (UGen (SEnv (smono_env E))) = UEnv (ep_mono E)"
  and ucanon_ep_mono [simp]: "ucanon (UEnv (ep_mono E)) = UEnv (ep_mono E)"
  by (cases E; simp)+

lemma ucanon_eq_iff:
  "ucanon \<A> = ucanon \<B> \<longleftrightarrow>
     \<A> = \<B> \<or> (\<exists>E. {\<A>, \<B>} = {UGen (smono (TEnv E)), UEnv (ep_mono E)})"
proof
  assume eq: "ucanon \<A> = ucanon \<B>"
  show "\<A> = \<B> \<or> (\<exists>E. {\<A>, \<B>} = {UGen (smono (TEnv E)), UEnv (ep_mono E)})"
  proof (cases "\<A> = \<B>")
    case False
    have smono_case: "\<exists>E. \<C> = UGen (smono (TEnv E)) \<and> ucanon \<C> = UEnv (ep_mono E)"
      if "ucanon \<C> \<noteq> \<C>" for \<C>
    proof (cases \<C> rule: ucanon.cases)
      case (1 m t)
      with that have "Btv_env (SE m t) = {}" by (auto split: if_splits)
      then obtain E where "SE m t = smono_env E"
        using Btv_env_empty_iff by blast
      with 1 show ?thesis by (metis smono.simps(2) ucanon_smono_env)
    qed (use that in auto)
    show ?thesis
    proof (cases "ucanon \<A> = \<A>")
      case True
      with False eq have "ucanon \<B> \<noteq> \<B>" by simp
      with smono_case obtain E where "\<B> = UGen (smono (TEnv E))" "ucanon \<B> = UEnv (ep_mono E)"
        by blast
      with True eq show ?thesis by auto
    next
      case A: False
      with smono_case obtain E where E: "\<A> = UGen (smono (TEnv E))" "ucanon \<A> = UEnv (ep_mono E)"
        by blast
      show ?thesis
      proof (cases "ucanon \<B> = \<B>")
        case True
        with E eq show ?thesis by auto
      next
        case B: False
        with smono_case obtain E' where "\<B> = UGen (smono (TEnv E'))" "ucanon \<B> = UEnv (ep_mono E')"
          by blast
        with E eq have "ep_mono E = ep_mono E'" by simp
        then have "E = E'" by simp
        with E \<open>\<B> = UGen (smono (TEnv E'))\<close> False show ?thesis by simp
      qed
    qed
  qed simp
next
  assume "\<A> = \<B> \<or> (\<exists>E. {\<A>, \<B>} = {UGen (smono (TEnv E)), UEnv (ep_mono E)})"
  then show "ucanon \<A> = ucanon \<B>"
    by (auto simp: doubleton_eq_iff)
qed

primrec Ftv_u :: "upoly \<Rightarrow> (tvar + evar) set" where
  "Ftv_u (UGen \<sigma>) = Ftv \<sigma>"
| "Ftv_u (UEnv \<Gamma>) = Ftv_ep \<Gamma>"

lemma stail_btv_empty_iff [simp]: "stail_btv t = {} \<longleftrightarrow> (\<exists>\<rho>. t = TFree \<rho>)"
  by (cases t) auto

lemma Ftv_u_ucanon [simp]: "Ftv_u (ucanon \<A>) = Ftv_u \<A>"
  by (induction \<A> rule: ucanon.induct) auto

definition Etv_u :: "upoly \<Rightarrow> evar set" where
  "Etv_u \<A> = {\<rho>. Inr \<rho> \<in> Ftv_u \<A>}"

text \<open>Well-formed united polytypes (formalization only, as in part 1).\<close>

primrec valid_u :: "upoly \<Rightarrow> bool" where
  "valid_u (UGen \<sigma>) = valid_sty \<sigma>"
| "valid_u (UEnv \<Gamma>) = valid_ep \<Gamma>"

lemma valid_u_ucanon [simp]: "valid_u (ucanon \<A>) \<longleftrightarrow> valid_u \<A>"
  by (induction \<A> rule: ucanon.induct) auto

lemmas Definition_9 = upoly.distinct ucanon_eq_iff

lemmas Definition_13 = Etv_def Etv_env_def Etv_ep_def Etv_u_def

subsection \<open>Definition 11: type substitutions on polytypes\<close>

text \<open>A type substitution acts on the free type variables of a scheme only; the bound variables
  are untouched (note H4: the renaming of the bound variables apart from \<open>var(\<theta>)\<close> is built into
  the representation).  For a free tail \<open>\<rho>\<close>, the bindings of \<open>\<rho>\<theta>\<close> are added and the tail becomes
  that of \<open>\<rho>\<theta>\<close>, as for monotypes; a bound tail and a quantified tail are kept.\<close>

primrec tsbinds :: "subst \<Rightarrow> stail \<Rightarrow> envty" where
  "tsbinds \<theta> (TFree \<rho>) = snd \<theta> \<rho>"
| "tsbinds \<theta> (TBnd \<rho>) = Env fmempty \<rho>"

primrec tstail :: "subst \<Rightarrow> stail \<Rightarrow> stail" where
  "tstail \<theta> (TFree \<rho>) = TFree (erow (snd \<theta> \<rho>))"
| "tstail \<theta> (TBnd \<rho>) = TBnd \<rho>"

primrec ssubst :: "subst \<Rightarrow> sty \<Rightarrow> sty" and ssubst_env :: "subst \<Rightarrow> senv \<Rightarrow> senv" where
  "ssubst \<theta> (SVar \<alpha>) = smono (fst \<theta> \<alpha>)"
| "ssubst \<theta> (SBnd i) = SBnd i"
| "ssubst \<theta> (SEnv e) = SEnv (ssubst_env \<theta> e)"
| "ssubst \<theta> (SFun s t) = SFun (ssubst \<theta> s) (ssubst \<theta> t)"
| "ssubst_env \<theta> (SE m t) = SE (fmmap (ssubst \<theta>) m ++\<^sub>f fmmap smono (ebinds (tsbinds \<theta> t))) (tstail \<theta> t)"

text \<open>For a quantified tail, the substitution adds no bindings: \<open>eptsbinds\<close> gives an environment
  monotype without bindings, whose tail \<open>EVar X 0\<close> is not used.\<close>

primrec eptsbinds :: "subst \<Rightarrow> eptail \<Rightarrow> envty" where
  "eptsbinds \<theta> (PFree \<rho>) = snd \<theta> \<rho>"
| "eptsbinds \<theta> (PAll X) = Env fmempty (EVar X 0)"

primrec eptstail :: "subst \<Rightarrow> eptail \<Rightarrow> eptail" where
  "eptstail \<theta> (PFree \<rho>) = PFree (erow (snd \<theta> \<rho>))"
| "eptstail \<theta> (PAll X) = PAll X"

primrec epsubst :: "subst \<Rightarrow> envpoly \<Rightarrow> envpoly" where
  "epsubst \<theta> (EP m T) = EP (fmmap (ssubst \<theta>) m ++\<^sub>f fmmap smono (ebinds (eptsbinds \<theta> T))) (eptstail \<theta> T)"

primrec usubst :: "subst \<Rightarrow> upoly \<Rightarrow> upoly" where
  "usubst \<theta> (UGen \<sigma>) = UGen (ssubst \<theta> \<sigma>)"
| "usubst \<theta> (UEnv \<Gamma>) = UEnv (epsubst \<theta> \<Gamma>)"

lemma ssubst_smono [simp]: "ssubst \<theta> (smono A) = smono (tsubst \<theta> A)"
  and ssubst_env_smono [simp]: "ssubst_env \<theta> (smono_env E) = smono_env (esubst \<theta> E)"
proof (induction A and E)
  case (Env m \<rho>)
  have "fmmap (ssubst \<theta> \<circ> smono) m = fmmap (smono \<circ> tsubst \<theta>) m"
    by (rule fmap.map_cong0) (simp add: Env.IH)
  then show ?case by (simp add: fmap.map_comp)
qed simp_all

lemma epsubst_ep_mono [simp]: "epsubst \<theta> (ep_mono E) = ep_mono (esubst \<theta> E)"
  by (cases E) (simp add: fmap.map_comp o_def)

lemma fst_scomp [simp]: "fst (\<theta> \<circ>\<^sub>s \<tau>) \<alpha> = tsubst \<tau> (fst \<theta> \<alpha>)"
  and snd_scomp [simp]: "snd (\<theta> \<circ>\<^sub>s \<tau>) \<rho> = esubst \<tau> (snd \<theta> \<rho>)"
  by (simp_all add: scomp_def)

text \<open>A valid instantiation followed by a type substitution is a valid instantiation.\<close>

lemma valid_inst_scomp: "valid_inst \<phi> \<Longrightarrow> valid_subst \<theta> \<Longrightarrow> valid_inst (\<phi> \<circ>\<^sub>s \<theta>)"
proof -
  assume v\<phi>: "valid_inst \<phi>" and v\<theta>: "valid_subst \<theta>"
  show ?thesis
    unfolding valid_inst_def fst_scomp snd_scomp
  proof (intro conjI allI)
    fix \<alpha>
    show "valid_ty (tsubst \<theta> (fst \<phi> \<alpha>))"
      using v\<theta> valid_instD(1)[OF v\<phi>] by (rule valid_tsubst)
  next
    fix \<rho>
    have vE: "valid_env (snd \<phi> \<rho>)" and d: "edom (snd \<phi> \<rho>) |\<inter>| pvar \<rho> = {||}"
      and p: "pvar \<rho> |\<subseteq>| pvar (erow (snd \<phi> \<rho>))"
      using v\<phi> by (simp_all add: valid_instD)
    have d': "edom (snd \<theta> (erow (snd \<phi> \<rho>))) |\<inter>| pvar (erow (snd \<phi> \<rho>)) = {||}"
      and p': "pvar (erow (snd \<phi> \<rho>)) |\<subseteq>| pvar (erow (snd \<theta> (erow (snd \<phi> \<rho>))))"
      using v\<theta> by (simp_all add: valid_substD)
    show "valid_env (esubst \<theta> (snd \<phi> \<rho>))"
      using v\<theta> vE by (rule valid_esubst)
    show "edom (esubst \<theta> (snd \<phi> \<rho>)) |\<inter>| pvar \<rho> = {||}"
      using d d' p by (auto simp: edom_esubst)
    show "pvar \<rho> |\<subseteq>| pvar (erow (esubst \<theta> (snd \<phi> \<rho>)))"
      using p p' by auto
  qed
qed

text \<open>A substitution applied to an environment monotype with added bindings.\<close>

lemma esubst_add: "esubst \<theta> (Env (m ++\<^sub>f ebinds E) (erow E)) =
    Env (fmmap (tsubst \<theta>) m ++\<^sub>f ebinds (esubst \<theta> E)) (erow (esubst \<theta> E))"
  by (cases E) simp

text \<open>Substitution commutes with instantiation: the instance of \<open>\<sigma>\<theta>\<close> by \<open>\<phi>\<theta>\<close> is the image
  under \<open>\<theta>\<close> of the instance of \<open>\<sigma>\<close> by \<open>\<phi>\<close>.\<close>

lemma sinst_ssubst: "sinst (\<phi> \<circ>\<^sub>s \<theta>) (ssubst \<theta> \<sigma>) = tsubst \<theta> (sinst \<phi> \<sigma>)"
  and sinst_env_ssubst: "sinst_env (\<phi> \<circ>\<^sub>s \<theta>) (ssubst_env \<theta> e) = esubst \<theta> (sinst_env \<phi> e)"
proof (induction \<sigma> and e)
  case (SE m t)
  have fm: "fmmap (\<lambda>s. sinst (\<phi> \<circ>\<^sub>s \<theta>) (ssubst \<theta> s)) m = fmmap (\<lambda>s. tsubst \<theta> (sinst \<phi> s)) m"
    by (rule fmap.map_cong0) (simp add: SE.IH)
  show ?case
  proof (cases t)
    case (TFree \<rho>)
    with fm show ?thesis by (simp add: fmap.map_comp o_def fmap.map_ident[unfolded id_def])
  next
    case (TBnd \<rho>)
    with fm show ?thesis by (simp add: fmap.map_comp o_def esubst_add del: esubst.simps)
  qed
qed simp_all

lemma valid_ssubst: "valid_subst \<theta> \<Longrightarrow> valid_sty \<sigma> \<Longrightarrow> valid_sty (ssubst \<theta> \<sigma>)"
  and valid_ssubst_env: "valid_subst \<theta> \<Longrightarrow> valid_senv e \<Longrightarrow> valid_senv (ssubst_env \<theta> e)"
proof (induction \<sigma> and e)
  case (SVar \<alpha>)
  then show ?case by (simp add: valid_substD(1))
next
  case (SE m t)
  have v: "valid_env (tsbinds \<theta> t)"
    using SE.prems(1) by (cases t) (simp_all add: valid_substD)
  have p: "pvar (strow t) |\<subseteq>| pvar (strow (tstail \<theta> t))"
    using SE.prems(1) by (cases t) (simp_all add: valid_substD)
  have b: "edom (tsbinds \<theta> t) |\<subseteq>| pvar (strow (tstail \<theta> t))"
    using SE.prems(1) by (cases t) (simp_all add: valid_subst_cond3)
  have ms: "valid_sty (ssubst \<theta> s)" if "fmlookup m x = Some s" for x s
    using SE.IH[of s] SE.prems that by (auto intro: fmranI simp: fmran'_alt_def)
  have dom: "fmdom (fmmap (ssubst \<theta>) m ++\<^sub>f fmmap smono (ebinds (tsbinds \<theta> t))) |\<subseteq>|
      pvar (strow (tstail \<theta> t))"
    using SE.prems(2) p b by auto
  have vals: "valid_sty s"
    if "fmlookup (fmmap (ssubst \<theta>) m ++\<^sub>f fmmap smono (ebinds (tsbinds \<theta> t))) x = Some s" for x s
  proof (cases "x |\<in>| edom (tsbinds \<theta> t)")
    case True
    with that obtain A where "elookup (tsbinds \<theta> t) x = Some A" and "s = smono A" by auto
    with v show ?thesis by (simp add: valid_ty_elookup)
  next
    case False
    with that obtain s' where "fmlookup m x = Some s'" and "s = ssubst \<theta> s'" by auto
    with ms show ?thesis by blast
  qed
  show ?case using dom vals by simp
qed simp_all

lemma valid_epsubst: "valid_subst \<theta> \<Longrightarrow> valid_ep \<Gamma> \<Longrightarrow> valid_ep (epsubst \<theta> \<Gamma>)"
proof (cases \<Gamma>)
  case (EP m T)
  assume vt: "valid_subst \<theta>" and v: "valid_ep \<Gamma>"
  show ?thesis
  proof (cases T)
    case (PFree \<rho>)
    have "valid_senv (ssubst_env \<theta> (SE m (TFree \<rho>)))"
      using vt v EP PFree by (intro valid_ssubst_env) auto
    then show ?thesis using EP PFree by simp
  next
    case (PAll X)
    have "valid_sty (ssubst \<theta> s)" if "fmlookup m x = Some s" for x s
      using vt v EP that by (auto intro: valid_ssubst)
    then show ?thesis using v EP PAll by auto
  qed
qed

text \<open>The example after Definition 11: \<open>(\<forall>\<alpha>.{x : \<alpha> \<rightarrow> \<beta>}\<rho>)[\<beta> := \<alpha> \<rightarrow> \<alpha>] \<equiv> \<forall>\<alpha>'.{x : \<alpha>' \<rightarrow> \<alpha> \<rightarrow> \<alpha>}\<rho>\<close>,
  as in part 1.\<close>

lemma example_3_2_subst:
  "ssubst (tsingle \<beta> (TVar \<alpha> \<rightarrow> TVar \<alpha>)) (SEnv (SE (fmupd x (SFun (SBnd 0) (SVar \<beta>)) fmempty) (TFree \<rho>)))
    = SEnv (SE (fmupd x (SFun (SBnd 0) (SFun (SVar \<alpha>) (SVar \<alpha>))) fmempty) (TFree \<rho>))"
  by (simp add: tsingle_def fmmap_fmupd)

text \<open>The free type variables of the result are \<open>\<alpha>\<close> and, with the extended \<open>Ftv\<close> of part 2
  (note H3), the tail \<open>\<rho>\<close>.\<close>

lemma example_3_2_subst_Ftv:
  "Ftv (SEnv (SE (fmupd x (SFun (SBnd 0) (SFun (SVar \<alpha>) (SVar \<alpha>))) fmempty) (TFree \<rho>))) = {Inl \<alpha>, Inr \<rho>}"
  by (auto simp: fmlookup_ran'_iff split: if_splits)

text \<open>Note G12, as in part 1: for a valid substitution and a valid environment polytype, the
  bindings added from \<open>\<rho>\<theta>\<close> are for other variables.  A quantified tail adds no bindings.\<close>

lemma epsubst_disjoint:
  assumes "valid_subst \<theta>" and "valid_ep \<Gamma>"
  shows "epdom \<Gamma> |\<inter>| edom (eptsbinds \<theta> (eptl \<Gamma>)) = {||}"
proof (cases \<Gamma>)
  case (EP m T)
  show ?thesis
  proof (cases T)
    case (PFree \<rho>)
    have "fmdom m |\<subseteq>| pvar \<rho>"
      using assms(2) EP PFree by simp
    moreover have "edom (snd \<theta> \<rho>) |\<inter>| pvar \<rho> = {||}"
      using assms(1) by (rule valid_substD)
    ultimately show ?thesis using EP PFree by auto
  qed (simp add: EP)
qed

subsection \<open>Definition 12: vector notation\<close>

text \<open>\<open>\<forall>\<nu>\<^sub>1\<dots>\<forall>\<nu>\<^sub>n.A\<close> is \<open>sforall [\<nu>\<^sub>1, \<dots>, \<nu>\<^sub>n] A\<close>, its instances are the images under the positive
  restrictions of instantiations to \<open>{\<nu>\<^sub>1, \<dots>, \<nu>\<^sub>n}\<close> (\<open>sinst_sforall\<close>), and
  \<open>{x\<^sub>1:A\<^sub>1}\<cdots>{x\<^sub>n:A\<^sub>n}\<rho>\<close> is \<open>env_of [(x\<^sub>1, A\<^sub>1), \<dots>, (x\<^sub>n, A\<^sub>n)] \<rho>\<close> (theory \<open>Types\<close>).\<close>

lemmas Definition_12 = sforall_def srestrict_def env_of.simps

subsection \<open>Definition 14: the variables of a substitution\<close>

text \<open>As in part 1: \<open>var(\<theta>)\<close> is the domain of \<open>\<theta>\<close> and the free type variables of both kinds of
  the images of the domain.\<close>

definition svar :: "subst \<Rightarrow> (tvar + evar) set" where
  "svar \<theta> = sdom \<theta> \<union> (\<Union>v \<in> sdom \<theta>. ftv (vimg \<theta> v))"

lemma sdom_subset_svar: "sdom \<theta> \<subseteq> svar \<theta>"
  by (simp add: svar_def)

lemma ftv_vimg_subset_svar: "v \<in> sdom \<theta> \<Longrightarrow> ftv (vimg \<theta> v) \<subseteq> svar \<theta>"
  by (auto simp: svar_def)

lemmas Definition_14 = svar_def

subsection \<open>Definition 15: positive and negative restriction\<close>

text \<open>As in part 1: the positive restriction is \<open>srestrict\<close> of the base session, and the
  negative restriction \<open>(\<theta>\<setminus>\<V>)\<close> is \<open>(\<theta> | (dom \<theta> - \<V>))\<close>.\<close>

definition snrestrict :: "subst \<Rightarrow> (tvar + evar) set \<Rightarrow> subst" where
  "snrestrict \<theta> V = srestrict \<theta> (sdom \<theta> - V)"

lemma sdom_snrestrict: "sdom (snrestrict \<theta> V) = sdom \<theta> - V"
  by (auto simp: snrestrict_def sdom_srestrict)

lemma vimg_snrestrict: "vimg (snrestrict \<theta> V) v = (if v \<in> sdom \<theta> - V then vimg \<theta> v else var_ty v)"
  by (simp add: snrestrict_def vimg_srestrict)

lemma valid_snrestrict: "valid_subst \<theta> \<Longrightarrow> valid_subst (snrestrict \<theta> V)"
  by (simp add: snrestrict_def valid_srestrict)

lemmas Definition_15 = srestrict_def sdom_srestrict vimg_srestrict
  snrestrict_def sdom_snrestrict vimg_snrestrict

subsection \<open>Operations on schemes\<close>

text \<open>Formalization only: basic properties of closing, instantiating, renaming and substituting
  schemes, for the later sections.\<close>

lemma fmlookup_fmmap_all [simp]:
  "(\<forall>x s. fmlookup (fmmap f m) x = Some s \<longrightarrow> P s) \<longleftrightarrow> (\<forall>x s. fmlookup m x = Some s \<longrightarrow> P (f s))"
  by auto

lemma all_fmlookup_map_iff [simp]:
  "(\<forall>x s. (\<exists>z. fmlookup m x = Some z \<and> f z = s) \<longrightarrow> P s) \<longleftrightarrow> (\<forall>x z. fmlookup m x = Some z \<longrightarrow> P (f z))"
  by blast

lemma elookup_None_iff: "elookup E x = None \<longleftrightarrow> x |\<notin>| edom E"
  by (cases E) (auto intro: fmdom_notI)

lemma ftv_elookup_subset:
  assumes "elookup E x = Some A"
  shows "ftv A \<subseteq> ftv_env E"
  using assms by (cases E) (auto intro: fmranI simp: fmran'_alt_def)

lemma Ftv_env_iff: "v \<in> Ftv_env (SE m t) \<longleftrightarrow> v \<in> stail_ftv t \<or> (\<exists>x s. fmlookup m x = Some s \<and> v \<in> Ftv s)"
  by (auto simp: fmlookup_ran'_iff dest: fmran'I)

lemma Btv_env_iff: "v \<in> Btv_env (SE m t) \<longleftrightarrow> v \<in> stail_btv t \<or> (\<exists>x s. fmlookup m x = Some s \<and> v \<in> Btv s)"
  by (auto simp: fmlookup_ran'_iff dest: fmran'I)

lemma stail_ftv_Inl [simp]: "Inl \<alpha> \<notin> stail_ftv t" and stail_btv_Inl [simp]: "Inl \<alpha> \<notin> stail_btv t"
  by (cases t; simp)+

subsubsection \<open>Closing free type variables\<close>

lemma sinst_sclose_map_ssubst: "sinst \<phi> (sclose_map g h \<sigma>) = sinst \<phi> (ssubst (map_subst g h \<phi>) \<sigma>)"
  and sinst_env_sclose_map_ssubst:
    "sinst_env \<phi> (sclose_map_env g h e) = sinst_env \<phi> (ssubst_env (map_subst g h \<phi>) e)"
proof (induction \<sigma> and e)
  case (SVar \<beta>)
  then show ?case by (simp split: option.split)
next
  case (SE m t)
  have fm: "fmmap (\<lambda>s. sinst \<phi> (sclose_map g h s)) m = fmmap (\<lambda>s. sinst \<phi> (ssubst (map_subst g h \<phi>) s)) m"
  proof (rule fmap.map_cong0)
    fix s
    assume "s \<in> fmran' m"
    then show "sinst \<phi> (sclose_map g h s) = sinst \<phi> (ssubst (map_subst g h \<phi>) s)"
      by (rule SE.IH)
  qed
  show ?case
  proof (cases t)
    case (TFree \<rho>)
    with fm show ?thesis
      by (cases "h \<rho>") (simp_all add: fmap.map_comp o_def fmap.map_ident[unfolded id_def])
  next
    case (TBnd \<rho>)
    with fm show ?thesis by (simp add: fmap.map_comp o_def)
  qed
qed simp_all

lemma Ftv_sclose_map [simp]: "Ftv (sclose_map g h \<sigma>) = Ftv \<sigma> - Inl ` dom g - Inr ` dom h"
  and Ftv_env_sclose_map [simp]: "Ftv_env (sclose_map_env g h e) = Ftv_env e - Inl ` dom g - Inr ` dom h"
proof (induction \<sigma> and e)
  case (SVar \<beta>)
  then show ?case by (auto split: option.split)
next
  case (SE m t)
  have tl: "stail_ftv (sclose_tail h t) = stail_ftv t - Inr ` dom h"
    by (cases t) (auto split: option.split)
  show ?case
    using SE.IH by (auto simp: tl cong: SUP_cong_simp)
qed auto

lemma dom_gen_tmap [simp]: "dom (gen_tmap S) = {\<alpha>. Inl \<alpha> \<in> S}"
  and dom_gen_emap [simp]: "dom (gen_emap S) = {\<rho>. Inr \<rho> \<in> S}"
  by (auto simp: gen_tmap_def gen_emap_def split: if_splits)

lemma Ftv_sgen: "Ftv (sgen S \<sigma>) = Ftv \<sigma> - S"
proof -
  have S: "Inl ` {\<alpha>. Inl \<alpha> \<in> S} \<union> Inr ` {\<rho>. Inr \<rho> \<in> S} = S"
  proof
    show "S \<subseteq> Inl ` {\<alpha>. Inl \<alpha> \<in> S} \<union> Inr ` {\<rho>. Inr \<rho> \<in> S}"
    proof
      fix v
      assume "v \<in> S"
      then show "v \<in> Inl ` {\<alpha>. Inl \<alpha> \<in> S} \<union> Inr ` {\<rho>. Inr \<rho> \<in> S}" by (cases v) auto
    qed
  qed auto
  have "Ftv (sgen S \<sigma>) = Ftv \<sigma> - (Inl ` {\<alpha>. Inl \<alpha> \<in> S} \<union> Inr ` {\<rho>. Inr \<rho> \<in> S})"
    by (simp only: Ftv_sclose_map dom_gen_tmap dom_gen_emap) blast
  then show ?thesis by (simp only: S)
qed

text \<open>The free type variables of \<open>\<forall>\<nu>\<^sub>1\<dots>\<forall>\<nu>\<^sub>n.A\<close> (note H3).\<close>

lemma Ftv_sforall [simp]: "Ftv (sforall \<nu>s A) = ftv A - set \<nu>s"
  unfolding sforall_def Ftv_sgen by simp

lemmas Definition_10 = Ftv.simps Ftv_env_SE Ftv_ep_EP Ftv_u.simps stail_ftv.simps eptail_ftv.simps
  Ftv_sforall

text \<open>The bound variables of a closing: those of \<open>\<sigma>\<close> and the names \<open>cl_name g h v\<close> of the closed
  free variables \<open>v\<close>.\<close>

definition cl_name :: "(tvar \<rightharpoonup> nat) \<Rightarrow> (evar \<rightharpoonup> evar) \<Rightarrow> tvar + evar \<Rightarrow> (tvar + evar) option" where
  "cl_name g h v = (case v of Inl \<beta> \<Rightarrow> map_option Inl (g \<beta>) | Inr \<rho> \<Rightarrow> map_option Inr (h \<rho>))"

lemma cl_name_simps [simp]:
  "cl_name g h (Inl \<beta>) = map_option Inl (g \<beta>)" "cl_name g h (Inr \<rho>) = map_option Inr (h \<rho>)"
  by (simp_all add: cl_name_def)

lemma Btv_sclose_map:
  "Btv (sclose_map g h \<sigma>) = Btv \<sigma> \<union> {w. \<exists>v \<in> Ftv \<sigma>. cl_name g h v = Some w}"
  and Btv_env_sclose_map:
  "Btv_env (sclose_map_env g h e) = Btv_env e \<union> {w. \<exists>v \<in> Ftv_env e. cl_name g h v = Some w}"
proof (induction \<sigma> and e)
  case (SVar \<beta>)
  then show ?case by (auto split: option.split)
next
  case (SE m t)
  have tl: "stail_btv (sclose_tail h t) = stail_btv t \<union> {w. \<exists>v \<in> stail_ftv t. cl_name g h v = Some w}"
    by (cases t) (auto split: option.split)
  show ?case
    using SE.IH by (auto simp: tl cong: SUP_cong_simp)
qed auto

lemma valid_sclose_map: "pvar_keep h \<Longrightarrow> valid_sty (sclose_map g h \<sigma>) \<longleftrightarrow> valid_sty \<sigma>"
  and valid_sclose_map_env: "pvar_keep h \<Longrightarrow> valid_senv (sclose_map_env g h e) \<longleftrightarrow> valid_senv e"
proof (induction \<sigma> and e)
  case (SVar \<beta>)
  then show ?case by (simp split: option.split)
next
  case (SE m t)
  have IH: "valid_sty (sclose_map g h s) \<longleftrightarrow> valid_sty s" if "fmlookup m x = Some s" for x s
    using SE.IH[OF fmran'I[OF that] SE.prems] .
  then have "(\<forall>x s. fmlookup m x = Some s \<longrightarrow> valid_sty (sclose_map g h s)) \<longleftrightarrow>
      (\<forall>x s. fmlookup m x = Some s \<longrightarrow> valid_sty s)"
    by blast
  moreover have "pvar (strow (sclose_tail h t)) = pvar (strow t)"
    using SE.prems by (cases t) (auto simp: pvar_keep_def split: option.split)
  ultimately show ?case
    by simp
qed simp_all

lemma sclose_map_idle:
  "(\<And>\<beta>. Inl \<beta> \<in> Ftv \<sigma> \<Longrightarrow> g \<beta> = None) \<Longrightarrow> (\<And>\<rho>. Inr \<rho> \<in> Ftv \<sigma> \<Longrightarrow> h \<rho> = None) \<Longrightarrow>
    sclose_map g h \<sigma> = \<sigma>"
  and sclose_map_env_idle:
  "(\<And>\<beta>. Inl \<beta> \<in> Ftv_env e \<Longrightarrow> g \<beta> = None) \<Longrightarrow> (\<And>\<rho>. Inr \<rho> \<in> Ftv_env e \<Longrightarrow> h \<rho> = None) \<Longrightarrow>
    sclose_map_env g h e = e"
proof (induction \<sigma> and e)
  case (SE m t)
  have "fmmap (sclose_map g h) m = m"
  proof (rule fmap.map_ident_strong)
    fix s
    assume s: "s \<in> fmran' m"
    show "sclose_map g h s = s"
      by (rule SE.IH[OF s]) (use s SE.prems in auto)
  qed
  moreover have "sclose_tail h t = t"
    using SE.prems by (cases t) auto
  ultimately show ?case by simp
qed auto

text \<open>Instantiating the variables that were just closed (for new names \<open>S\<close>) is substituting.\<close>

lemma spinst_sclose_map:
  "(\<And>\<beta> i. g \<beta> = Some i \<Longrightarrow> Inl i \<in> S) \<Longrightarrow> (\<And>\<rho> \<rho>'. h \<rho> = Some \<rho>' \<Longrightarrow> Inr \<rho>' \<in> S) \<Longrightarrow>
    S \<inter> Btv \<sigma> = {} \<Longrightarrow> spinst \<phi> S (sclose_map g h \<sigma>) = ssubst (map_subst g h \<phi>) \<sigma>"
  and spinst_env_sclose_map:
  "(\<And>\<beta> i. g \<beta> = Some i \<Longrightarrow> Inl i \<in> S) \<Longrightarrow> (\<And>\<rho> \<rho>'. h \<rho> = Some \<rho>' \<Longrightarrow> Inr \<rho>' \<in> S) \<Longrightarrow>
    S \<inter> Btv_env e = {} \<Longrightarrow> spinst_env \<phi> S (sclose_map_env g h e) = ssubst_env (map_subst g h \<phi>) e"
proof (induction \<sigma> and e)
  case (SVar \<beta>)
  then show ?case by (auto split: option.split)
next
  case (SE m t)
  have "fmmap (\<lambda>s. spinst \<phi> S (sclose_map g h s)) m = fmmap (ssubst (map_subst g h \<phi>)) m"
  proof (rule fmap.map_cong0)
    fix s
    assume s: "s \<in> fmran' m"
    show "spinst \<phi> S (sclose_map g h s) = ssubst (map_subst g h \<phi>) s"
      by (rule SE.IH[OF s]) (use s SE.prems in auto)
  qed
  moreover have "Inr \<rho> \<notin> S" if "t = TBnd \<rho>" for \<rho>
    using SE.prems(3) that by auto
  ultimately show ?case
    using SE.prems(2) by (cases t) (auto simp: fmap.map_comp o_def split: option.split)
next
  case (SFun s1 s2)
  then show ?case by (simp add: Int_Un_distrib)
qed auto

subsubsection \<open>Substitution\<close>

lemma ssubst_id [simp]: "ssubst id_subst \<sigma> = \<sigma>"
  and ssubst_env_id [simp]: "ssubst_env id_subst e = e"
proof (induction \<sigma> and e)
  case (SE m t)
  have "fmmap (ssubst id_subst) m = m"
    by (rule fmap.map_ident_strong) (rule SE.IH)
  then show ?case by (cases t) (simp_all add: id_subst_def)
qed (simp_all add: id_subst_def)

lemma epsubst_id [simp]: "epsubst id_subst \<Gamma> = \<Gamma>"
proof (cases \<Gamma>)
  case (EP m T)
  have "fmmap (ssubst id_subst) m = m"
    by (rule fmap.map_ident_strong) simp
  then show ?thesis using EP by (cases T) (simp_all add: id_subst_def)
qed

lemma ssubst_scomp: "ssubst (\<theta> \<circ>\<^sub>s \<tau>) \<sigma> = ssubst \<tau> (ssubst \<theta> \<sigma>)"
  and ssubst_env_scomp: "ssubst_env (\<theta> \<circ>\<^sub>s \<tau>) e = ssubst_env \<tau> (ssubst_env \<theta> e)"
proof (induction \<sigma> and e)
  case (SE m t)
  have "fmmap (ssubst (\<theta> \<circ>\<^sub>s \<tau>)) m = fmmap (\<lambda>s. ssubst \<tau> (ssubst \<theta> s)) m"
  proof (rule fmap.map_cong0)
    fix s
    assume "s \<in> fmran' m"
    then show "ssubst (\<theta> \<circ>\<^sub>s \<tau>) s = ssubst \<tau> (ssubst \<theta> s)"
      by (rule SE.IH)
  qed
  then show ?case
    by (cases t) (simp_all add: ebinds_esubst fmap.map_comp o_def)
qed simp_all

lemma epsubst_scomp: "epsubst (\<theta> \<circ>\<^sub>s \<tau>) \<Gamma> = epsubst \<tau> (epsubst \<theta> \<Gamma>)"
proof (cases \<Gamma>)
  case (EP m T)
  have "fmmap (ssubst (\<theta> \<circ>\<^sub>s \<tau>)) m = fmmap (\<lambda>s. ssubst \<tau> (ssubst \<theta> s)) m"
    by (rule fmap.map_cong0) (rule ssubst_scomp)
  then show ?thesis using EP
    by (cases T) (simp_all add: ebinds_esubst fmap.map_comp o_def)
qed

lemma ssubst_cong: "sagree \<theta> \<tau> (Ftv \<sigma>) \<Longrightarrow> ssubst \<theta> \<sigma> = ssubst \<tau> \<sigma>"
  and ssubst_env_cong: "sagree \<theta> \<tau> (Ftv_env e) \<Longrightarrow> ssubst_env \<theta> e = ssubst_env \<tau> e"
proof (induction \<sigma> and e)
  case (SVar \<alpha>)
  then show ?case by (simp add: sagree_def)
next
  case (SFun s t)
  then show ?case by (auto intro: sagree_mono)
next
  case (SE m t)
  have "fmmap (ssubst \<theta>) m = fmmap (ssubst \<tau>) m"
  proof (rule fmap.map_cong0)
    fix s
    assume s: "s \<in> fmran' m"
    then have "Ftv s \<subseteq> Ftv_env (SE m t)"
      by auto
    then show "ssubst \<theta> s = ssubst \<tau> s"
      using SE.IH[OF s] SE.prems by (auto intro: sagree_mono)
  qed
  moreover have "snd \<theta> \<rho> = snd \<tau> \<rho>" if "t = TFree \<rho>" for \<rho>
    using SE.prems that by (simp add: sagree_def)
  ultimately show ?case by (cases t) simp_all
qed simp_all

lemma ssubst_idle: "sdom \<theta> \<inter> Ftv \<sigma> = {} \<Longrightarrow> ssubst \<theta> \<sigma> = \<sigma>"
  using ssubst_cong[of \<theta> id_subst \<sigma>] by (simp add: sagree_id_subst_iff)

lemma ssubst_env_idle: "sdom \<theta> \<inter> Ftv_env e = {} \<Longrightarrow> ssubst_env \<theta> e = e"
  using ssubst_env_cong[of \<theta> id_subst e] by (simp add: sagree_id_subst_iff)

lemma Ftv_ssubst: "Ftv (ssubst \<theta> \<sigma>) \<subseteq> (\<Union>v \<in> Ftv \<sigma>. ftv (vimg \<theta> v))"
  and Ftv_env_ssubst: "Ftv_env (ssubst_env \<theta> e) \<subseteq> (\<Union>v \<in> Ftv_env e. ftv (vimg \<theta> v))"
proof (induction \<sigma> and e)
  case (SVar \<alpha>)
  then show ?case by (simp add: vimg_def)
next
  case (SE m t)
  let ?R = "\<Union>v \<in> Ftv_env (SE m t). ftv (vimg \<theta> v)"
  have ms: "Ftv (ssubst \<theta> s) \<subseteq> ?R" if "s \<in> fmran' m" for s
  proof -
    have "Ftv s \<subseteq> Ftv_env (SE m t)" using that by auto
    then show ?thesis using SE.IH[OF that] by blast
  qed
  have bs: "ftv A \<subseteq> ?R" if "elookup (tsbinds \<theta> t) x = Some A" for x A
  proof (cases t)
    case (TFree \<rho>)
    have "ftv A \<subseteq> ftv_env (snd \<theta> \<rho>)" using that TFree by (simp add: ftv_elookup_subset)
    then show ?thesis using TFree by (auto simp: vimg_def)
  next
    case (TBnd \<rho>)
    with that show ?thesis by simp
  qed
  have tl: "stail_ftv (tstail \<theta> t) \<subseteq> ?R"
  proof (cases t)
    case (TFree \<rho>)
    have "Inr (erow (snd \<theta> \<rho>)) \<in> ftv_env (snd \<theta> \<rho>)" by (cases "snd \<theta> \<rho>") simp
    then show ?thesis using TFree by (auto simp: vimg_def)
  qed simp
  have mr: "Ftv s \<subseteq> ?R" if "s \<in> fmran' (fmmap (ssubst \<theta>) m ++\<^sub>f fmmap smono (ebinds (tsbinds \<theta> t)))" for s
  proof -
    from that obtain x where lk: "fmlookup (fmmap (ssubst \<theta>) m ++\<^sub>f fmmap smono (ebinds (tsbinds \<theta> t))) x = Some s"
      by (auto simp: fmlookup_ran'_iff)
    show ?thesis
    proof (cases "x |\<in>| edom (tsbinds \<theta> t)")
      case True
      with lk obtain A where "elookup (tsbinds \<theta> t) x = Some A" and "s = smono A" by auto
      with bs show ?thesis by simp
    next
      case False
      with lk obtain s' where "fmlookup m x = Some s'" and "s = ssubst \<theta> s'" by auto
      with ms show ?thesis by (auto intro: fmran'I)
    qed
  qed
  show ?case using tl mr by (simp only: ssubst_env.simps Ftv_env_SE) blast
qed auto

lemma Btv_ssubst_subset: "Btv (ssubst \<theta> \<sigma>) \<subseteq> Btv \<sigma>"
  and Btv_env_ssubst_subset: "Btv_env (ssubst_env \<theta> e) \<subseteq> Btv_env e"
proof (induction \<sigma> and e)
  case (SE m t)
  have ms: "Btv (ssubst \<theta> s) \<subseteq> Btv_env (SE m t)" if "s \<in> fmran' m" for s
  proof -
    have "Btv s \<subseteq> Btv_env (SE m t)" using that by auto
    then show ?thesis using SE.IH[OF that] by blast
  qed
  have tl: "stail_btv (tstail \<theta> t) \<subseteq> Btv_env (SE m t)"
    by (cases t) simp_all
  have mr: "Btv s \<subseteq> Btv_env (SE m t)"
    if "s \<in> fmran' (fmmap (ssubst \<theta>) m ++\<^sub>f fmmap smono (ebinds (tsbinds \<theta> t)))" for s
  proof -
    from that obtain x where lk: "fmlookup (fmmap (ssubst \<theta>) m ++\<^sub>f fmmap smono (ebinds (tsbinds \<theta> t))) x = Some s"
      by (auto simp: fmlookup_ran'_iff)
    show ?thesis
    proof (cases "x |\<in>| edom (tsbinds \<theta> t)")
      case True
      with lk obtain A where "s = smono A" by auto
      then show ?thesis by simp
    next
      case False
      with lk obtain s' where "fmlookup m x = Some s'" and "s = ssubst \<theta> s'" by auto
      with ms show ?thesis by (auto intro: fmran'I)
    qed
  qed
  show ?case using tl mr by (simp only: ssubst_env.simps Btv_env_SE) blast
qed auto

subsubsection \<open>Substitution on environment polytypes\<close>

lemma epdom_epsubst: "epdom (epsubst \<theta> \<Gamma>) = epdom \<Gamma> |\<union>| edom (eptsbinds \<theta> (eptl \<Gamma>))"
  by (cases \<Gamma>) simp

lemma eptl_epsubst [simp]: "eptl (epsubst \<theta> \<Gamma>) = eptstail \<theta> (eptl \<Gamma>)"
  by (cases \<Gamma>) simp

lemma eplookup_epsubst:
  "eplookup (epsubst \<theta> \<Gamma>) x =
    (if x |\<in>| edom (eptsbinds \<theta> (eptl \<Gamma>)) then map_option smono (elookup (eptsbinds \<theta> (eptl \<Gamma>)) x)
     else map_option (ssubst \<theta>) (eplookup \<Gamma> x))"
  by (cases \<Gamma>) simp

lemma epsubst_ext:
  assumes "valid_subst \<theta>" and "x |\<in>| eptpvar (eptl \<Gamma>)"
  shows "epsubst \<theta> (\<lblot>x : \<sigma>\<rblot> \<Gamma>) = \<lblot>x : ssubst \<theta> \<sigma>\<rblot> (epsubst \<theta> \<Gamma>)"
proof (cases \<Gamma>)
  case (EP m T)
  have "x |\<notin>| edom (eptsbinds \<theta> T)"
  proof (cases T)
    case (PFree \<rho>)
    have "edom (snd \<theta> \<rho>) |\<inter>| pvar \<rho> = {||}" using assms(1) by (rule valid_substD)
    then show ?thesis using assms(2) EP PFree by auto
  qed simp
  then have nx: "x |\<notin>| edom (eptsbinds \<theta> (eptl \<Gamma>))" using EP by simp
  show ?thesis
  proof (rule ep_eqI)
    show "eptl (epsubst \<theta> (\<lblot>x : \<sigma>\<rblot> \<Gamma>)) = eptl (\<lblot>x : ssubst \<theta> \<sigma>\<rblot> (epsubst \<theta> \<Gamma>))" by simp
    fix y
    show "eplookup (epsubst \<theta> (\<lblot>x : \<sigma>\<rblot> \<Gamma>)) y = eplookup (\<lblot>x : ssubst \<theta> \<sigma>\<rblot> (epsubst \<theta> \<Gamma>)) y"
      using nx by (auto simp: eplookup_epsubst)
  qed
qed

text \<open>Removing a binding.\<close>

primrec ep_drop :: "var \<Rightarrow> envpoly \<Rightarrow> envpoly" where
  "ep_drop x (EP m T) = EP (fmdrop x m) T"

lemma epdom_ep_drop [simp]: "epdom (ep_drop x \<Gamma>) = epdom \<Gamma> |-| {|x|}"
  by (cases \<Gamma>) simp

lemma eptl_ep_drop [simp]: "eptl (ep_drop x \<Gamma>) = eptl \<Gamma>"
  by (cases \<Gamma>) simp

lemma eplookup_ep_drop [simp]: "eplookup (ep_drop x \<Gamma>) y = (if x = y then None else eplookup \<Gamma> y)"
  by (cases \<Gamma>) simp

lemma ep_ext_drop: "eplookup \<Gamma> x = Some \<sigma> \<Longrightarrow> \<lblot>x : \<sigma>\<rblot> (ep_drop x \<Gamma>) = \<Gamma>"
  by (rule ep_eqI) auto

lemma ep_drop_ext [simp]: "ep_drop x (\<lblot>x : \<sigma>\<rblot> \<Gamma>) = ep_drop x \<Gamma>"
  by (rule ep_eqI) auto

lemma ep_drop_idle: "x |\<notin>| epdom \<Gamma> \<Longrightarrow> ep_drop x \<Gamma> = \<Gamma>"
  by (cases \<Gamma>) (simp add: fmdrop_idle)

lemma valid_ep_drop: "valid_ep \<Gamma> \<Longrightarrow> valid_ep (ep_drop x \<Gamma>)"
  by (cases \<Gamma>) auto

lemma Ftv_ep_lookup: "eplookup \<Gamma> x = Some \<sigma> \<Longrightarrow> Ftv \<sigma> \<subseteq> Ftv_ep \<Gamma>"
  by (cases \<Gamma>) (auto intro: fmran'I)

lemma fmran'_fmdrop_subset: "fmran' (fmdrop x m) \<subseteq> fmran' m"
  by (auto simp: fmlookup_ran'_iff split: if_splits)

lemma Ftv_ep_drop: "Ftv_ep (ep_drop x \<Gamma>) \<subseteq> Ftv_ep \<Gamma>"
proof (cases \<Gamma>)
  case (EP m T)
  then show ?thesis using fmran'_fmdrop_subset[of x m] by auto
qed

lemma valid_ep_lookup: "valid_ep \<Gamma> \<Longrightarrow> eplookup \<Gamma> x = Some \<sigma> \<Longrightarrow> valid_sty \<sigma>"
  by (cases \<Gamma>) auto

subsubsection \<open>Renaming bound variables\<close>

text \<open>\<open>srename g k \<sigma>\<close> renames the bound index \<open>i\<close> to \<open>g i\<close> and the bound tail \<open>\<rho>\<close> to \<open>k \<rho>\<close>.  For
  a valid result, \<open>k\<close> must keep \<open>PVar\<close> (\<open>pvar_keep_fun k\<close>).\<close>

primrec srename_tail :: "(evar \<Rightarrow> evar) \<Rightarrow> stail \<Rightarrow> stail" where
  "srename_tail k (TFree \<rho>) = TFree \<rho>"
| "srename_tail k (TBnd \<rho>) = TBnd (k \<rho>)"

primrec srename :: "(nat \<Rightarrow> nat) \<Rightarrow> (evar \<Rightarrow> evar) \<Rightarrow> sty \<Rightarrow> sty"
  and srename_env :: "(nat \<Rightarrow> nat) \<Rightarrow> (evar \<Rightarrow> evar) \<Rightarrow> senv \<Rightarrow> senv" where
  "srename g k (SVar \<alpha>) = SVar \<alpha>"
| "srename g k (SBnd i) = SBnd (g i)"
| "srename g k (SEnv e) = SEnv (srename_env g k e)"
| "srename g k (SFun s t) = SFun (srename g k s) (srename g k t)"
| "srename_env g k (SE m t) = SE (fmmap (srename g k) m) (srename_tail k t)"

definition pvar_keep_fun :: "(evar \<Rightarrow> evar) \<Rightarrow> bool" where
  "pvar_keep_fun k \<longleftrightarrow> (\<forall>\<rho>. pvar (k \<rho>) = pvar \<rho>)"

definition sren :: "subst \<Rightarrow> (nat \<Rightarrow> nat) \<Rightarrow> (evar \<Rightarrow> evar) \<Rightarrow> subst" where
  "sren \<phi> g k = (\<lambda>i. fst \<phi> (g i), \<lambda>\<rho>. snd \<phi> (k \<rho>))"

lemma sren_simps [simp]: "fst (sren \<phi> g k) i = fst \<phi> (g i)" "snd (sren \<phi> g k) \<rho> = snd \<phi> (k \<rho>)"
  by (simp_all add: sren_def)

lemma valid_sren:
  assumes "valid_inst \<phi>" and "pvar_keep_fun k"
  shows "valid_inst (sren \<phi> g k)"
proof -
  have p: "pvar (k \<rho>) = pvar \<rho>" for \<rho> using assms(2) by (simp add: pvar_keep_fun_def)
  show ?thesis
    unfolding valid_inst_def sren_simps
  proof (intro conjI allI)
    fix i
    show "valid_ty (fst \<phi> (g i))" using assms(1) by (rule valid_instD)
  next
    fix \<rho>
    show "valid_env (snd \<phi> (k \<rho>))" using assms(1) by (rule valid_instD)
    show "edom (snd \<phi> (k \<rho>)) |\<inter>| pvar \<rho> = {||}"
      using valid_instD(3)[OF assms(1), of "k \<rho>"] by (simp add: p)
    show "pvar \<rho> |\<subseteq>| pvar (erow (snd \<phi> (k \<rho>)))"
      using valid_instD(4)[OF assms(1), of "k \<rho>"] by (simp add: p)
  qed
qed

lemma sinst_srename: "sinst \<phi> (srename g k \<sigma>) = sinst (sren \<phi> g k) \<sigma>"
  and sinst_env_srename: "sinst_env \<phi> (srename_env g k e) = sinst_env (sren \<phi> g k) e"
proof (induction \<sigma> and e)
  case (SE m t)
  have "fmmap (\<lambda>s. sinst \<phi> (srename g k s)) m = fmmap (sinst (sren \<phi> g k)) m"
    by (rule fmap.map_cong0) (rule SE.IH)
  then show ?case by (cases t) (simp_all add: fmap.map_comp o_def)
qed simp_all

lemma srename_smono [simp]: "srename g k (smono A) = smono A"
  and srename_env_smono [simp]: "srename_env g k (smono_env E) = smono_env E"
proof (induction A and E)
  case (Env m \<rho>)
  have "fmmap (srename g k \<circ> smono) m = fmmap smono m"
    by (rule fmap.map_cong0) (simp add: Env.IH)
  then show ?case by (simp add: fmap.map_comp)
qed simp_all

lemma Btv_srename [simp]: "Btv (srename g k \<sigma>) = map_sum g k ` Btv \<sigma>"
  and Btv_env_srename [simp]: "Btv_env (srename_env g k e) = map_sum g k ` Btv_env e"
proof (induction \<sigma> and e)
  case (SE m t)
  have tl: "stail_btv (srename_tail k t) = map_sum g k ` stail_btv t"
    by (cases t) simp_all
  show ?case using SE.IH by (auto simp: tl image_Un image_UN cong: SUP_cong_simp)
qed (auto simp: image_Un)

lemma Ftv_srename [simp]: "Ftv (srename g k \<sigma>) = Ftv \<sigma>"
  and Ftv_env_srename [simp]: "Ftv_env (srename_env g k e) = Ftv_env e"
proof (induction \<sigma> and e)
  case (SE m t)
  have tl: "stail_ftv (srename_tail k t) = stail_ftv t"
    by (cases t) simp_all
  show ?case using SE.IH by (auto simp: tl cong: SUP_cong_simp)
qed auto

lemma valid_srename: "pvar_keep_fun k \<Longrightarrow> valid_sty (srename g k \<sigma>) \<longleftrightarrow> valid_sty \<sigma>"
  and valid_srename_env: "pvar_keep_fun k \<Longrightarrow> valid_senv (srename_env g k e) \<longleftrightarrow> valid_senv e"
proof (induction \<sigma> and e)
  case (SE m t)
  have IH: "valid_sty (srename g k s) \<longleftrightarrow> valid_sty s" if "fmlookup m x = Some s" for x s
    using SE.IH[OF fmran'I[OF that] SE.prems] .
  then have "(\<forall>x s. fmlookup m x = Some s \<longrightarrow> valid_sty (srename g k s)) \<longleftrightarrow>
      (\<forall>x s. fmlookup m x = Some s \<longrightarrow> valid_sty s)"
    by blast
  moreover have "pvar (strow (srename_tail k t)) = pvar (strow t)"
    using SE.prems by (cases t) (simp_all add: pvar_keep_fun_def)
  ultimately show ?case by simp
qed simp_all

lemma srename_cong:
  "(\<And>i. Inl i \<in> Btv \<sigma> \<Longrightarrow> g i = g' i) \<Longrightarrow> (\<And>\<rho>. Inr \<rho> \<in> Btv \<sigma> \<Longrightarrow> k \<rho> = k' \<rho>) \<Longrightarrow>
    srename g k \<sigma> = srename g' k' \<sigma>"
  and srename_env_cong:
  "(\<And>i. Inl i \<in> Btv_env e \<Longrightarrow> g i = g' i) \<Longrightarrow> (\<And>\<rho>. Inr \<rho> \<in> Btv_env e \<Longrightarrow> k \<rho> = k' \<rho>) \<Longrightarrow>
    srename_env g k e = srename_env g' k' e"
proof (induction \<sigma> and e)
  case (SE m t)
  have "fmmap (srename g k) m = fmmap (srename g' k') m"
  proof (rule fmap.map_cong0)
    fix s
    assume s: "s \<in> fmran' m"
    show "srename g k s = srename g' k' s"
      by (rule SE.IH[OF s]) (use s SE.prems in auto)
  qed
  moreover have "srename_tail k t = srename_tail k' t"
    using SE.prems by (cases t) auto
  ultimately show ?case by simp
qed auto

lemma srename_id [simp]: "srename (\<lambda>i. i) (\<lambda>\<rho>. \<rho>) \<sigma> = \<sigma>"
  and srename_env_id [simp]: "srename_env (\<lambda>i. i) (\<lambda>\<rho>. \<rho>) e = e"
proof (induction \<sigma> and e)
  case (SE m t)
  have "fmmap (srename (\<lambda>i. i) (\<lambda>\<rho>. \<rho>)) m = m"
    by (rule fmap.map_ident_strong) (rule SE.IH)
  then show ?case by (cases t) simp_all
qed simp_all

lemma srename_srename: "srename g k (srename g' k' \<sigma>) = srename (g \<circ> g') (k \<circ> k') \<sigma>"
  and srename_env_srename: "srename_env g k (srename_env g' k' e) = srename_env (g \<circ> g') (k \<circ> k') e"
proof (induction \<sigma> and e)
  case (SE m t)
  have "fmmap (\<lambda>s. srename g k (srename g' k' s)) m = fmmap (srename (g \<circ> g') (k \<circ> k')) m"
    by (rule fmap.map_cong0) (rule SE.IH)
  then show ?case by (cases t) (simp_all add: fmap.map_comp o_def)
qed simp_all

lemma srename_inv:
  assumes "inj_on g {i. Inl i \<in> Btv \<sigma>}" and "inj_on k {\<rho>. Inr \<rho> \<in> Btv \<sigma>}"
  shows "srename (inv_into {i. Inl i \<in> Btv \<sigma>} g) (inv_into {\<rho>. Inr \<rho> \<in> Btv \<sigma>} k) (srename g k \<sigma>) = \<sigma>"
proof -
  have "srename (inv_into {i. Inl i \<in> Btv \<sigma>} g) (inv_into {\<rho>. Inr \<rho> \<in> Btv \<sigma>} k) (srename g k \<sigma>) =
      srename (inv_into {i. Inl i \<in> Btv \<sigma>} g \<circ> g) (inv_into {\<rho>. Inr \<rho> \<in> Btv \<sigma>} k \<circ> k) \<sigma>"
    by (rule srename_srename)
  also have "\<dots> = srename (\<lambda>i. i) (\<lambda>\<rho>. \<rho>) \<sigma>"
    by (rule srename_cong) (simp_all add: assms)
  finally show ?thesis by simp
qed

lemma ssubst_srename: "ssubst \<theta> (srename g k \<sigma>) = srename g k (ssubst \<theta> \<sigma>)"
  and ssubst_env_srename: "ssubst_env \<theta> (srename_env g k e) = srename_env g k (ssubst_env \<theta> e)"
proof (induction \<sigma> and e)
  case (SE m t)
  have "fmmap (\<lambda>s. ssubst \<theta> (srename g k s)) m = fmmap (\<lambda>s. srename g k (ssubst \<theta> s)) m"
    by (rule fmap.map_cong0) (rule SE.IH)
  then show ?case by (cases t) (simp_all add: fmap.map_comp o_def)
qed simp_all

subsubsection \<open>Substitution and quantification\<close>

text \<open>The clause \<open>(\<forall>\<nu>\<^sub>1\<dots>\<forall>\<nu>\<^sub>n.A)\<theta> = \<forall>\<nu>\<^sub>1\<dots>\<forall>\<nu>\<^sub>n.(A\<theta>)\<close> of Definition 11 for \<open>\<nu>\<^sub>1, \<dots>, \<nu>\<^sub>n \<notin> var(\<theta>)\<close>, for
  variables of both kinds (note H4): substituting commutes with closing variables that the
  substitution neither changes nor brings in.\<close>

lemma sclose_map_smono_idle:
  assumes "\<And>\<beta>. Inl \<beta> \<in> ftv A \<Longrightarrow> g \<beta> = None" and "\<And>\<rho>. Inr \<rho> \<in> ftv A \<Longrightarrow> h \<rho> = None"
  shows "sclose_map g h (smono A) = smono A"
  by (rule sclose_map_idle) (use assms in simp_all)

lemma ssubst_sclose_map:
  assumes g: "\<And>\<beta>. g \<beta> \<noteq> None \<Longrightarrow> Inl \<beta> \<notin> svar \<theta>" and h: "\<And>\<rho>. h \<rho> \<noteq> None \<Longrightarrow> Inr \<rho> \<notin> svar \<theta>"
  shows "ssubst \<theta> (sclose_map g h \<sigma>) = sclose_map g h (ssubst \<theta> \<sigma>)"
    and "ssubst_env \<theta> (sclose_map_env g h e) = sclose_map_env g h (ssubst_env \<theta> e)"
proof -
  have idle: "sclose_map g h (smono A) = smono A" if "ftv A \<subseteq> svar \<theta>" for A
  proof (rule sclose_map_smono_idle)
    show "g \<beta> = None" if "Inl \<beta> \<in> ftv A" for \<beta>
      using g that \<open>ftv A \<subseteq> svar \<theta>\<close> by blast
    show "h \<rho> = None" if "Inr \<rho> \<in> ftv A" for \<rho>
      using h that \<open>ftv A \<subseteq> svar \<theta>\<close> by blast
  qed
  have row: "snd \<theta> \<rho> = Env fmempty \<rho>" if "Inr \<rho> \<notin> sdom \<theta>" for \<rho>
    using that by (simp add: in_sdom_iff)
  have binds: "sclose_map g h (smono A) = smono A" if "elookup (snd \<theta> \<rho>) x = Some A" for \<rho> x A
  proof (rule idle)
    have \<rho>: "Inr \<rho> \<in> sdom \<theta>"
      using that row by fastforce
    have "ftv A \<subseteq> ftv (vimg \<theta> (Inr \<rho>))"
      using ftv_elookup_subset[OF that] by simp
    also have "\<dots> \<subseteq> svar \<theta>"
      using \<rho> by (rule ftv_vimg_subset_svar)
    finally show "ftv A \<subseteq> svar \<theta>" .
  qed
  have erow: "h (erow (snd \<theta> \<rho>)) = None" if "h \<rho> = None" for \<rho>
  proof (cases "Inr \<rho> \<in> sdom \<theta>")
    case True
    have "Inr (erow (snd \<theta> \<rho>)) \<in> ftv (vimg \<theta> (Inr \<rho>))"
      by (cases "snd \<theta> \<rho>") simp
    then have "Inr (erow (snd \<theta> \<rho>)) \<in> svar \<theta>"
      using True ftv_vimg_subset_svar by blast
    then show ?thesis using h by blast
  next
    case False
    then show ?thesis using that row by simp
  qed
  show "ssubst \<theta> (sclose_map g h \<sigma>) = sclose_map g h (ssubst \<theta> \<sigma>)"
    and "ssubst_env \<theta> (sclose_map_env g h e) = sclose_map_env g h (ssubst_env \<theta> e)"
  proof (induction \<sigma> and e)
    case (SVar \<beta>)
    show ?case
    proof (cases "g \<beta>")
      case None
      have "sclose_map g h (smono (fst \<theta> \<beta>)) = smono (fst \<theta> \<beta>)"
      proof (cases "Inl \<beta> \<in> sdom \<theta>")
        case True
        then have "ftv (fst \<theta> \<beta>) \<subseteq> svar \<theta>"
          using ftv_vimg_subset_svar[of "Inl \<beta>" \<theta>] by simp
        then show ?thesis by (rule idle)
      next
        case False
        then show ?thesis using None by (simp add: in_sdom_iff)
      qed
      then show ?thesis using None by simp
    next
      case (Some i)
      have "Inl \<beta> \<notin> svar \<theta>"
        by (rule g) (simp add: Some)
      then have "Inl \<beta> \<notin> sdom \<theta>"
        using sdom_subset_svar by blast
      then show ?thesis using Some by (simp add: in_sdom_iff)
    qed
  next
    case (SE m t)
    have fm: "fmmap (\<lambda>s. ssubst \<theta> (sclose_map g h s)) m = fmmap (\<lambda>s. sclose_map g h (ssubst \<theta> s)) m"
      by (rule fmap.map_cong0) (rule SE.IH)
    have add: "fmmap (sclose_map g h) (fmmap (ssubst \<theta>) m ++\<^sub>f fmmap smono (ebinds E)) =
        fmmap (\<lambda>s. sclose_map g h (ssubst \<theta> s)) m ++\<^sub>f fmmap smono (ebinds E)"
      if "\<And>x A. elookup E x = Some A \<Longrightarrow> sclose_map g h (smono A) = smono A" for E
    proof (rule fmap_ext)
      fix x
      show "fmlookup (fmmap (sclose_map g h) (fmmap (ssubst \<theta>) m ++\<^sub>f fmmap smono (ebinds E))) x =
          fmlookup (fmmap (\<lambda>s. sclose_map g h (ssubst \<theta> s)) m ++\<^sub>f fmmap smono (ebinds E)) x"
      proof (cases "elookup E x")
        case None
        then show ?thesis by (simp add: elookup_None_iff option.map_comp o_def)
      next
        case (Some A)
        then have "x |\<in>| edom E" using elookup_None_iff[of E x] by auto
        with Some that[OF Some] show ?thesis by simp
      qed
    qed
    show ?case
    proof (cases t)
      case (TFree \<rho>)
      show ?thesis
      proof (cases "h \<rho>")
        case None
        have "fmmap (sclose_map g h) (fmmap (ssubst \<theta>) m ++\<^sub>f fmmap smono (ebinds (snd \<theta> \<rho>))) =
            fmmap (\<lambda>s. sclose_map g h (ssubst \<theta> s)) m ++\<^sub>f fmmap smono (ebinds (snd \<theta> \<rho>))"
          by (rule add) (rule binds)
        with TFree None fm erow[OF None] show ?thesis
          by (simp add: fmap.map_comp o_def)
      next
        case (Some \<rho>')
        have "Inr \<rho> \<notin> svar \<theta>"
          by (rule h) (simp add: Some)
        then have "Inr \<rho> \<notin> sdom \<theta>"
          using sdom_subset_svar by blast
        then have "snd \<theta> \<rho> = Env fmempty \<rho>" by (rule row)
        with TFree Some fm show ?thesis
          by (simp add: fmap.map_comp o_def)
      qed
    next
      case (TBnd \<rho>)
      with fm show ?thesis by (simp add: fmap.map_comp o_def)
    qed
  qed simp_all
qed

lemmas ssubst_env_sclose_map_env = ssubst_sclose_map(2)

lemma ssubst_sgen:
  assumes "\<And>v. v \<in> S \<Longrightarrow> v \<notin> svar \<theta>"
  shows "ssubst \<theta> (sgen S \<sigma>) = sgen S (ssubst \<theta> \<sigma>)"
proof (rule ssubst_sclose_map(1))
  show "Inl \<beta> \<notin> svar \<theta>" if "gen_tmap S \<beta> \<noteq> None" for \<beta>
    using that assms by (auto simp: gen_tmap_def split: if_splits)
  show "Inr \<rho> \<notin> svar \<theta>" if "gen_emap S \<rho> \<noteq> None" for \<rho>
    using that assms by (auto simp: gen_emap_def split: if_splits)
qed

lemma ssubst_sforall:
  assumes "\<And>v. v \<in> set \<nu>s \<Longrightarrow> v \<notin> svar \<theta>"
  shows "ssubst \<theta> (sforall \<nu>s A) = sforall \<nu>s (tsubst \<theta> A)"
proof -
  have "ssubst \<theta> (sgen (set \<nu>s) (smono A)) = sgen (set \<nu>s) (ssubst \<theta> (smono A))"
    using assms by (rule ssubst_sgen)
  then show ?thesis by (simp add: sforall_def)
qed

text \<open>Substitution respects the identification of an environment monotype as a general
  monotype and as an environment polytype (\<open>ucanon\<close>), as in part 1.\<close>

lemma ucanon_usubst_ucanon: "ucanon (usubst \<theta> (ucanon \<A>)) = ucanon (usubst \<theta> \<A>)"
proof (induction \<A> rule: ucanon.induct)
  case (1 m t)
  show ?case
  proof (cases "Btv_env (SE m t) = {}")
    case True
    then obtain \<rho> where t: "t = TFree \<rho>"
      by (cases t) auto
    have "Btv_env (ssubst_env \<theta> (SE m t)) = {}"
      using True Btv_env_ssubst_subset[of \<theta> "SE m t"] by blast
    with True t show ?thesis
      by simp
  next
    case False
    then show ?thesis
      by (simp only: ucanon.simps if_False)
  qed
qed simp_all

lemma usubst_respects_ucanon:
  "ucanon \<A> = ucanon \<B> \<Longrightarrow> ucanon (usubst \<theta> \<A>) = ucanon (usubst \<theta> \<B>)"
  by (metis ucanon_usubst_ucanon)

lemmas Definition_11 = tsubst.simps esubst.simps valid_subst_def sdom_def
  ssubst.simps ssubst_env.simps tsbinds.simps tstail.simps
  epsubst.simps eptsbinds.simps eptstail.simps usubst.simps ssubst_sclose_map ssubst_sforall

subsubsection \<open>Fresh environment type variables\<close>

text \<open>For every finite set of variables and every finite set \<open>X\<close> of term variables, there is an
  environment type variable outside the set with \<open>PVar = X\<close> (as \<open>fresh_evar\<close> of the base
  session, for sets).\<close>

lemma fresh_evar_set:
  assumes "finite V"
  obtains \<rho> where "Inr \<rho> \<notin> V" and "pvar \<rho> = X"
proof -
  have "finite (Inr -` V :: evar set)"
    using assms by (rule finite_vimageI) simp
  then have "infinite ({\<rho>. pvar \<rho> = X} - Inr -` V)"
    using pvar_inverse_infinite by (rule Diff_infinite_finite)
  then obtain \<rho> where "\<rho> \<in> {\<rho>. pvar \<rho> = X} - Inr -` V"
    using infinite_imp_nonempty by blast
  then show ?thesis using that by blast
qed

subsubsection \<open>The instances of a scheme\<close>

definition sinsts :: "sty \<Rightarrow> ty set" where
  "sinsts \<sigma> = {sinst \<phi> \<sigma> | \<phi>. valid_inst \<phi>}"

lemma ex_valid_inst: "\<exists>\<phi>. valid_inst \<phi>"
  using valid_inst_id by blast

lemma sinsts_smono [simp]: "sinsts (smono A) = {A}"
  using ex_valid_inst by (auto simp: sinsts_def simp del: split_paired_Ex)

lemma sinsts_nonempty: "sinsts \<sigma> \<noteq> {}"
  using ex_valid_inst by (auto simp: sinsts_def simp del: split_paired_Ex)

lemma valid_sinsts: "valid_sty \<sigma> \<Longrightarrow> A \<in> sinsts \<sigma> \<Longrightarrow> valid_ty A"
  by (auto simp: sinsts_def simp del: split_paired_Ex intro: valid_sinst)

text \<open>An injective renaming of the bound variables that keeps \<open>PVar\<close> does not change the
  instances.\<close>

lemma sinsts_srename:
  assumes g: "inj_on g {i. Inl i \<in> Btv \<sigma>}" and k: "inj_on k {\<rho>. Inr \<rho> \<in> Btv \<sigma>}"
    and pk: "pvar_keep_fun k"
  shows "sinsts (srename g k \<sigma>) = sinsts \<sigma>"
proof
  show "sinsts (srename g k \<sigma>) \<subseteq> sinsts \<sigma>"
  proof
    fix A
    assume "A \<in> sinsts (srename g k \<sigma>)"
    then obtain \<phi> where v\<phi>: "valid_inst \<phi>" and A: "A = sinst \<phi> (srename g k \<sigma>)"
      by (auto simp: sinsts_def simp del: split_paired_Ex)
    have "valid_inst (sren \<phi> g k)" using v\<phi> pk by (rule valid_sren)
    moreover have "A = sinst (sren \<phi> g k) \<sigma>" using A by (simp add: sinst_srename)
    ultimately show "A \<in> sinsts \<sigma>" by (auto simp: sinsts_def simp del: split_paired_Ex)
  qed
  show "sinsts \<sigma> \<subseteq> sinsts (srename g k \<sigma>)"
  proof
    fix A
    assume "A \<in> sinsts \<sigma>"
    then obtain \<psi> where v\<psi>: "valid_inst \<psi>" and A: "A = sinst \<psi> \<sigma>"
      by (auto simp: sinsts_def simp del: split_paired_Ex)
    define G where "G = {i. Inl i \<in> Btv \<sigma>}"
    define K where "K = {\<rho>. Inr \<rho> \<in> Btv \<sigma>}"
    define \<phi> where "\<phi> = (\<lambda>j. if j \<in> g ` G then fst \<psi> (the_inv_into G g j) else TVar j,
      \<lambda>\<rho>'. if \<rho>' \<in> k ` K then snd \<psi> (the_inv_into K k \<rho>') else Env fmempty \<rho>')"
    have gi: "the_inv_into G g (g i) = i" if "i \<in> G" for i
      using g that by (simp add: G_def the_inv_into_f_f)
    have ki: "the_inv_into K k (k \<rho>) = \<rho>" if "\<rho> \<in> K" for \<rho>
      using k that by (simp add: K_def the_inv_into_f_f)
    have vt: "valid_ty (fst \<phi> j)" for j
      using v\<psi> by (simp add: \<phi>_def valid_instD)
    have ve: "valid_env (snd \<phi> \<rho>') \<and> edom (snd \<phi> \<rho>') |\<inter>| pvar \<rho>' = {||} \<and>
        pvar \<rho>' |\<subseteq>| pvar (erow (snd \<phi> \<rho>'))" for \<rho>'
    proof (cases "\<rho>' \<in> k ` K")
      case True
      then obtain \<rho> where \<rho>: "\<rho> \<in> K" and eq: "\<rho>' = k \<rho>" by blast
      have p: "pvar \<rho>' = pvar \<rho>" using pk eq by (simp add: pvar_keep_fun_def)
      have "snd \<phi> \<rho>' = snd \<psi> \<rho>" using True \<rho> eq ki by (simp add: \<phi>_def)
      then show ?thesis using v\<psi> p by (simp add: valid_instD)
    next
      case False
      then show ?thesis by (simp add: \<phi>_def)
    qed
    have v\<phi>: "valid_inst \<phi>" unfolding valid_inst_def using vt ve by blast
    have "sinst (sren \<phi> g k) \<sigma> = sinst \<psi> \<sigma>"
    proof (rule sinst_cong)
      fix v
      assume v: "v \<in> Btv \<sigma>"
      show "vimg (sren \<phi> g k) v = vimg \<psi> v"
      proof (cases v)
        case (Inl i)
        then have "i \<in> G" using v by (simp add: G_def)
        then show ?thesis using Inl gi by (simp add: vimg_def \<phi>_def)
      next
        case (Inr \<rho>)
        then have "\<rho> \<in> K" using v by (simp add: K_def)
        then show ?thesis using Inr ki by (simp add: vimg_def \<phi>_def)
      qed
    qed
    then have "A = sinst \<phi> (srename g k \<sigma>)" by (simp add: A sinst_srename)
    with v\<phi> show "A \<in> sinsts (srename g k \<sigma>)" by (auto simp: sinsts_def simp del: split_paired_Ex)
  qed
qed

end
