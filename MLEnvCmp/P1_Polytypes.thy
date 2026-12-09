theory P1_Polytypes
  imports LambdaEnv2_Base.Type_Subst
begin

section \<open>Types and polytypes of \<open>ML\<^sub>e\<^sub>n\<^sub>v\<close> (Section 3.2)\<close>

text \<open>
  Definitions 5--15 of \<^verbatim>\<open>md/3-2-revised.md\<close> (notes G10--G13).

  The monotypes of Definitions 5 and 6 are those of the base session (theory \<open>Types\<close>):
  general type variables are natural numbers, an environment type variable \<open>\<rho>\<close> is
  \<open>EVar X n\<close> with \<open>PVar(\<rho>) = X\<close>, and an environment monotype \<open>{x\<^sub>1:A\<^sub>1}\<cdots>{x\<^sub>n:A\<^sub>n}\<rho>\<close> is
  \<open>Env m \<rho>\<close> with a finite map \<open>m\<close>.  Type substitutions on monotypes (Definition 11) are
  those of the theory \<open>Type_Subst\<close>.

  Polytypes are new.  They are represented locally nameless (decision 2 of \<^verbatim>\<open>PLAN.md\<close>).  A
  type scheme is a monotype in which some general type variables are replaced by bound
  indices \<open>SBnd i\<close>, and all bound indices of a scheme are quantified.  So \<open>\<forall>\<alpha>\<^sub>1\<dots>\<forall>\<alpha>\<^sub>n.A\<close> is
  represented by the scheme obtained from \<open>A\<close> by replacing each \<open>\<alpha>\<^sub>i\<close> by an index.
  Consequently:
  \<^item> a scheme has no list of quantifiers, so it cannot express an order of quantifiers
    (Definition 7) or a vacuous quantifier \<open>\<forall>\<alpha>\<close> where \<open>\<alpha>\<close> does not occur;
  \<^item> a substitution acts only on free type variables, so it never captures a variable, and
    the renaming of bound type variables in Definition 11 is not needed.

  But the numbering of the indices is part of the value.  For example,
  \<open>sforall [0, 1] (TVar 0 \<rightarrow> TVar 1)\<close> and \<open>sforall [1, 0] (TVar 0 \<rightarrow> TVar 1)\<close> are different
  schemes, and a vacuous quantifier in a list changes the numbering: \<open>sforall [0, 1] (TVar 1)\<close>
  is \<open>SBnd 1\<close>, but \<open>sforall [1] (TVar 1)\<close> is \<open>SBnd 0\<close>.  Such schemes differ only by an
  injective renaming of their indices (\<open>srename\<close>), and they have the same instances
  (\<open>sinsts_srename\<close>).  The typing relations of the later sections are shown to treat them
  alike where this is needed.
\<close>

subsection \<open>Definitions 5 and 6: prohibited variables and monotypes\<close>

text \<open>Definition 5: \<open>pvar\<close> is \<open>PVar\<close>, and every finite set of term variables is \<open>PVar(\<rho>)\<close> for
  infinitely many \<open>\<rho>\<close>.  Definition 6: the conditions 2 and 3 on environment monotypes are
  the validity \<open>valid_env\<close> (the variables of a finite map are distinct automatically), and
  environment monotypes are not distinguished by the order of their bindings.\<close>

lemmas Definition_5 = pvar.simps pvar_inverse_infinite

lemmas Definition_6 = valid_ty.simps valid_env_iff env_ext_commute

subsection \<open>Type schemes\<close>

text \<open>\<open>sty\<close> are the schemes of general types and \<open>senv\<close> the schemes of environment types.
  \<open>SBnd i\<close> is a bound general type variable.  Environment type variables are never bound:
  Definition 7 quantifies general type variables only.\<close>

datatype (plugins del: "quickcheck") sty =
    SVar tvar
  | SBnd nat
  | SEnv senv
  | SFun sty sty
and senv = SE "(var, sty) fmap" evar

text \<open>The monotypes are embedded as the schemes without bound indices (\<open>smono\<close>; the name
  \<open>mono\<close> would hide the constant \<open>mono\<close> of Main); \<open>to_ty\<close> is the inverse on those schemes.
  Its value on a bound index (\<open>TVar 0\<close>) is arbitrary: \<open>to_ty\<close> is used only for schemes
  without bound indices (\<open>smono_to_ty\<close>).\<close>

primrec smono :: "ty \<Rightarrow> sty" and smono_env :: "envty \<Rightarrow> senv" where
  "smono (TVar \<alpha>) = SVar \<alpha>"
| "smono (TEnv E) = SEnv (smono_env E)"
| "smono (A \<rightarrow> B) = SFun (smono A) (smono B)"
| "smono_env (Env m \<rho>) = SE (fmmap smono m) \<rho>"

primrec to_ty :: "sty \<Rightarrow> ty" and to_env :: "senv \<Rightarrow> envty" where
  "to_ty (SVar \<alpha>) = TVar \<alpha>"
| "to_ty (SBnd i) = TVar 0"
| "to_ty (SEnv e) = TEnv (to_env e)"
| "to_ty (SFun s t) = to_ty s \<rightarrow> to_ty t"
| "to_env (SE m \<rho>) = Env (fmmap to_ty m) \<rho>"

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

text \<open>The bound indices of a scheme.\<close>

primrec sbnd :: "sty \<Rightarrow> nat set" and sbnd_env :: "senv \<Rightarrow> nat set" where
  "sbnd (SVar \<alpha>) = {}"
| "sbnd (SBnd i) = {i}"
| "sbnd (SEnv e) = sbnd_env e"
| "sbnd (SFun s t) = sbnd s \<union> sbnd t"
| "sbnd_env (SE m \<rho>) = \<Union> (fset (fmran (fmmap sbnd m)))"

lemma sbnd_smono [simp]: "sbnd (smono A) = {}"
  and sbnd_env_smono [simp]: "sbnd_env (smono_env E) = {}"
  by (induction A and E) (auto simp: fmran'_alt_def)

lemma smono_to_ty: "sbnd \<sigma> = {} \<Longrightarrow> smono (to_ty \<sigma>) = \<sigma>"
  and smono_to_env: "sbnd_env e = {} \<Longrightarrow> smono_env (to_env e) = e"
proof (induction \<sigma> and e)
  case (SE m \<rho>)
  have "fmmap (smono \<circ> to_ty) m = m"
  proof (rule fmap.map_ident_strong)
    fix s
    assume s: "s \<in> fmran' m"
    then have "sbnd s = {}"
      using SE.prems by (auto simp: fmran'_alt_def)
    with s show "(smono \<circ> to_ty) s = s"
      using SE.IH by simp
  qed
  then show ?case by (simp add: fmap.map_comp)
qed simp_all

lemma sbnd_empty_iff: "sbnd \<sigma> = {} \<longleftrightarrow> (\<exists>A. \<sigma> = smono A)"
  by (metis smono_to_ty sbnd_smono)

lemma sbnd_env_empty_iff: "sbnd_env e = {} \<longleftrightarrow> (\<exists>E. e = smono_env E)"
  by (metis smono_to_env sbnd_env_smono)

subsection \<open>Instantiation, and the quantifier of Definition 7\<close>

text \<open>\<open>sinst f \<sigma>\<close> instantiates every bound index \<open>i\<close> of \<open>\<sigma>\<close> by the monotype \<open>f i\<close>; its values
  are the instances \<open>A[\<alpha>\<^sub>1 := A\<^sub>1, \<dots>, \<alpha>\<^sub>n := A\<^sub>n]\<close> of \<open>\<forall>\<alpha>\<^sub>1\<dots>\<forall>\<alpha>\<^sub>n.A\<close>.\<close>

primrec sinst :: "(nat \<Rightarrow> ty) \<Rightarrow> sty \<Rightarrow> ty" and sinst_env :: "(nat \<Rightarrow> ty) \<Rightarrow> senv \<Rightarrow> envty" where
  "sinst f (SVar \<alpha>) = TVar \<alpha>"
| "sinst f (SBnd i) = f i"
| "sinst f (SEnv e) = TEnv (sinst_env f e)"
| "sinst f (SFun s t) = sinst f s \<rightarrow> sinst f t"
| "sinst_env f (SE m \<rho>) = Env (fmmap (sinst f) m) \<rho>"

lemma sinst_smono [simp]: "sinst f (smono A) = A"
  and sinst_env_smono [simp]: "sinst_env f (smono_env E) = E"
proof (induction A and E)
  case (Env m \<rho>)
  have "fmmap (sinst f \<circ> smono) m = m"
    by (rule fmap.map_ident_strong) (simp add: Env.IH)
  then show ?case by (simp add: fmap.map_comp)
qed simp_all

lemma sinst_cong: "(\<And>i. i \<in> sbnd \<sigma> \<Longrightarrow> f i = g i) \<Longrightarrow> sinst f \<sigma> = sinst g \<sigma>"
  and sinst_env_cong: "(\<And>i. i \<in> sbnd_env e \<Longrightarrow> f i = g i) \<Longrightarrow> sinst_env f e = sinst_env g e"
proof (induction \<sigma> and e)
  case (SE m \<rho>)
  have "fmmap (sinst f) m = fmmap (sinst g) m"
  proof (rule fmap.map_cong0)
    fix s
    assume s: "s \<in> fmran' m"
    then have "\<And>i. i \<in> sbnd s \<Longrightarrow> f i = g i"
      using SE.prems by (auto simp: fmran'_alt_def)
    with s show "sinst f s = sinst g s"
      using SE.IH by blast
  qed
  then show ?case by simp
qed simp_all

text \<open>\<open>sopen i A \<sigma>\<close> instantiates the bound index \<open>i\<close> only: if \<open>\<sigma>\<close> is \<open>\<forall>\<alpha>.\<sigma>'\<close> with \<open>\<alpha>\<close> as
  the index \<open>i\<close>, it is \<open>\<sigma>'[\<alpha> := A]\<close>.  Conversely, \<open>sclose \<alpha> i \<sigma>\<close> (below) turns the free type
  variable \<open>\<alpha>\<close> into the bound index \<open>i\<close>: for an index \<open>i\<close> that does not occur in \<open>\<sigma>\<close>, it is
  \<open>\<forall>\<alpha>.\<sigma>\<close>.  (The index must be new: \<open>sclose 0 0 (SFun (SVar 0) (SBnd 0))\<close> is
  \<open>SFun (SBnd 0) (SBnd 0)\<close>.)  These facts are \<open>sinst_sopen\<close>, \<open>sinst_sclose\<close> and
  \<open>sopen_sclose\<close> in the subsection on the operations on schemes below.\<close>

primrec sopen :: "nat \<Rightarrow> ty \<Rightarrow> sty \<Rightarrow> sty" and sopen_env :: "nat \<Rightarrow> ty \<Rightarrow> senv \<Rightarrow> senv" where
  "sopen i A (SVar \<alpha>) = SVar \<alpha>"
| "sopen i A (SBnd j) = (if j = i then smono A else SBnd j)"
| "sopen i A (SEnv e) = SEnv (sopen_env i A e)"
| "sopen i A (SFun s t) = SFun (sopen i A s) (sopen i A t)"
| "sopen_env i A (SE m \<rho>) = SE (fmmap (sopen i A) m) \<rho>"

subsection \<open>Definitions 10 and 13: free type variables\<close>

text \<open>\<open>Ftv\<close> is the set of the free general type variables (Definition 10) and \<open>Etv\<close> the set of
  the environment type variables (Definition 13).  For monotypes they are the two parts of
  the set \<open>ftv\<close> of the base session, which contains both kinds of variables (it is the
  extended \<open>Ftv\<close> of the Note at the beginning of Section 5).\<close>

primrec Ftv :: "sty \<Rightarrow> tvar set" and Ftv_env :: "senv \<Rightarrow> tvar set" where
  "Ftv (SVar \<alpha>) = {\<alpha>}"
| "Ftv (SBnd i) = {}"
| "Ftv (SEnv e) = Ftv_env e"
| "Ftv (SFun s t) = Ftv s \<union> Ftv t"
| "Ftv_env (SE m \<rho>) = \<Union> (fset (fmran (fmmap Ftv m)))"

primrec Etv :: "sty \<Rightarrow> evar set" and Etv_env :: "senv \<Rightarrow> evar set" where
  "Etv (SVar \<alpha>) = {}"
| "Etv (SBnd i) = {}"
| "Etv (SEnv e) = Etv_env e"
| "Etv (SFun s t) = Etv s \<union> Etv t"
| "Etv_env (SE m \<rho>) = insert \<rho> (\<Union> (fset (fmran (fmmap Etv m))))"

lemma Ftv_smono: "Ftv (smono A) = {\<alpha>. Inl \<alpha> \<in> ftv A}"
  and Ftv_env_smono: "Ftv_env (smono_env E) = {\<alpha>. Inl \<alpha> \<in> ftv_env E}"
  by (induction A and E) (auto simp: fmran'_alt_def)

lemma Etv_smono: "Etv (smono A) = {\<rho>. Inr \<rho> \<in> ftv A}"
  and Etv_env_smono: "Etv_env (smono_env E) = {\<rho>. Inr \<rho> \<in> ftv_env E}"
  by (induction A and E) (auto simp: fmran'_alt_def)

subsection \<open>Validity\<close>

text \<open>A scheme is valid if every environment scheme in it satisfies the conditions of
  Definitions 6 and 8 (\<open>{x\<^sub>1, \<dots>, x\<^sub>n} \<subseteq> PVar(\<rho>)\<close>).\<close>

primrec valid_sty :: "sty \<Rightarrow> bool" and valid_senv :: "senv \<Rightarrow> bool" where
  "valid_sty (SVar \<alpha>) = True"
| "valid_sty (SBnd i) = True"
| "valid_sty (SEnv e) = valid_senv e"
| "valid_sty (SFun s t) = (valid_sty s \<and> valid_sty t)"
| "valid_senv (SE m \<rho>) = (fmdom m |\<subseteq>| pvar \<rho> \<and> fmpred (\<lambda>_ b. b) (fmmap valid_sty m))"

lemma valid_senv_iff:
  "valid_senv (SE m \<rho>) \<longleftrightarrow> fmdom m |\<subseteq>| pvar \<rho> \<and> (\<forall>x s. fmlookup m x = Some s \<longrightarrow> valid_sty s)"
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

lemma valid_sinst: "valid_sty \<sigma> \<Longrightarrow> (\<And>i. valid_ty (f i)) \<Longrightarrow> valid_ty (sinst f \<sigma>)"
  and valid_sinst_env: "valid_senv e \<Longrightarrow> (\<And>i. valid_ty (f i)) \<Longrightarrow> valid_env (sinst_env f e)"
proof (induction \<sigma> and e)
  case (SE m \<rho>)
  then show ?case by (auto intro: fmranI simp: fmran'_alt_def)
qed simp_all

subsection \<open>Definition 8: environment polytypes\<close>

text \<open>An environment polytype \<open>{x\<^sub>1:\<sigma>\<^sub>1}\<cdots>{x\<^sub>n:\<sigma>\<^sub>n}\<rho>\<close> is \<open>EP m \<rho>\<close> with a finite map \<open>m\<close> from
  term variables to schemes.  Each binding has its own quantifiers: the same index in two
  bindings stands for two different bound variables.  (In an environment scheme \<open>SE m \<rho>\<close>,
  which represents \<open>\<forall>\<alpha>\<^sub>1\<dots>\<forall>\<alpha>\<^sub>n.E\<close>, the quantifiers are shared by all bindings.)  As for
  monotypes, the variables are distinct, and the order of the bindings does not matter
  (\<open>ep_ext_commute\<close>).  \<open>\<lblot>x : \<sigma>\<rblot> \<Gamma>\<close> is \<open>{x:\<sigma>}\<Gamma>\<close>.\<close>

datatype (plugins del: "quickcheck") envpoly = EP "(var, sty) fmap" evar

primrec epdom :: "envpoly \<Rightarrow> var fset" where
  "epdom (EP m \<rho>) = fmdom m"

primrec eprow :: "envpoly \<Rightarrow> evar" where
  "eprow (EP m \<rho>) = \<rho>"

primrec eplookup :: "envpoly \<Rightarrow> var \<Rightarrow> sty option" where
  "eplookup (EP m \<rho>) = fmlookup m"

primrec epbinds :: "envpoly \<Rightarrow> (var, sty) fmap" where
  "epbinds (EP m \<rho>) = m"

primrec ep_ext :: "var \<Rightarrow> sty \<Rightarrow> envpoly \<Rightarrow> envpoly"  ("\<lblot>_ : _\<rblot> _" [0, 0, 91] 91) where
  "\<lblot>x : \<sigma>\<rblot> (EP m \<rho>) = EP (fmupd x \<sigma> m) \<rho>"

lemma epdom_ext [simp]: "epdom (\<lblot>x : \<sigma>\<rblot> \<Gamma>) = finsert x (epdom \<Gamma>)"
  by (cases \<Gamma>) simp

lemma eprow_ext [simp]: "eprow (\<lblot>x : \<sigma>\<rblot> \<Gamma>) = eprow \<Gamma>"
  by (cases \<Gamma>) simp

lemma eplookup_ext [simp]: "eplookup (\<lblot>x : \<sigma>\<rblot> \<Gamma>) y = (if x = y then Some \<sigma> else eplookup \<Gamma> y)"
  by (cases \<Gamma>) simp

lemma ep_eqI: "eprow \<Gamma> = eprow \<Gamma>' \<Longrightarrow> (\<And>x. eplookup \<Gamma> x = eplookup \<Gamma>' x) \<Longrightarrow> \<Gamma> = \<Gamma>'"
  by (cases \<Gamma>; cases \<Gamma>') (auto intro: fmap_ext)

lemma ep_ext_commute: "x \<noteq> y \<Longrightarrow> \<lblot>x : \<sigma>\<rblot> \<lblot>y : \<tau>\<rblot> \<Gamma> = \<lblot>y : \<tau>\<rblot> \<lblot>x : \<sigma>\<rblot> \<Gamma>"
  by (cases \<Gamma>) (simp add: fmupd_reorder_neq)

primrec valid_ep :: "envpoly \<Rightarrow> bool" where
  "valid_ep (EP m \<rho>) \<longleftrightarrow> fmdom m |\<subseteq>| pvar \<rho> \<and> (\<forall>x s. fmlookup m x = Some s \<longrightarrow> valid_sty s)"

primrec Ftv_ep :: "envpoly \<Rightarrow> tvar set" where
  "Ftv_ep (EP m \<rho>) = \<Union> (fset (fmran (fmmap Ftv m)))"

primrec Etv_ep :: "envpoly \<Rightarrow> evar set" where
  "Etv_ep (EP m \<rho>) = insert \<rho> (\<Union> (fset (fmran (fmmap Etv m))))"

lemma valid_ep_ext:
  assumes "x |\<notin>| epdom \<Gamma>"
  shows "valid_ep (\<lblot>x : \<sigma>\<rblot> \<Gamma>) \<longleftrightarrow> x |\<in>| pvar (eprow \<Gamma>) \<and> valid_sty \<sigma> \<and> valid_ep \<Gamma>"
  using assms by (cases \<Gamma>) (auto simp: fmdom_notD split: if_splits)

lemma Ftv_ep_ext:
  assumes "x |\<notin>| epdom \<Gamma>"
  shows "Ftv_ep (\<lblot>x : \<sigma>\<rblot> \<Gamma>) = Ftv \<sigma> \<union> Ftv_ep \<Gamma>"
  using assms by (cases \<Gamma>) (simp add: fmmap_fmupd fmran_fmupd_new fmdom_notD)

lemma Etv_ep_ext:
  assumes "x |\<notin>| epdom \<Gamma>"
  shows "Etv_ep (\<lblot>x : \<sigma>\<rblot> \<Gamma>) = Etv \<sigma> \<union> Etv_ep \<Gamma>"
  using assms by (cases \<Gamma>) (auto simp: fmmap_fmupd fmran_fmupd_new fmdom_notD)

text \<open>An environment monotype is an environment polytype whose bindings are monotypes.\<close>

definition ep_mono :: "envty \<Rightarrow> envpoly" where
  "ep_mono E = EP (fmmap smono (ebinds E)) (erow E)"

lemma ep_mono_Env [simp]: "ep_mono (Env m \<rho>) = EP (fmmap smono m) \<rho>"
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

lemma Ftv_ep_mono [simp]: "Ftv_ep (ep_mono E) = Ftv_env (smono_env E)"
  and Etv_ep_mono [simp]: "Etv_ep (ep_mono E) = Etv_env (smono_env E)"
  by (cases E; simp)+

lemmas Definition_8 = envpoly.inject valid_ep.simps ep_ext_commute

subsection \<open>Definition 7: general polytypes\<close>

text \<open>A general polytype \<open>\<forall>\<alpha>\<^sub>1\<dots>\<forall>\<alpha>\<^sub>n.A\<close> is a scheme \<open>\<sigma> :: sty\<close>; its monotypes are the
  schemes without bound indices.  \<open>sclose_map g \<sigma>\<close> turns every free type variable \<open>\<beta>\<close> with
  \<open>g \<beta> = Some i\<close> into the bound index \<open>i\<close>; \<open>sclose \<alpha> i\<close> does so for \<open>\<alpha>\<close> alone.
  \<open>sforall \<alpha>s A\<close> is \<open>\<forall>\<alpha>\<^sub>1\<dots>\<forall>\<alpha>\<^sub>n.A\<close> for the list \<open>\<alpha>s = [\<alpha>\<^sub>1, \<dots>, \<alpha>\<^sub>n]\<close>: the variable \<open>\<alpha>\<^sub>i\<close>
  becomes the position of its first occurrence in the list.  Its instances are the
  monotypes \<open>A[\<alpha>\<^sub>1 := A\<^sub>1, \<dots>, \<alpha>\<^sub>n := A\<^sub>n]\<close> (\<open>sinst_sforall\<close>).\<close>

primrec sclose_map :: "(tvar \<rightharpoonup> nat) \<Rightarrow> sty \<Rightarrow> sty"
  and sclose_map_env :: "(tvar \<rightharpoonup> nat) \<Rightarrow> senv \<Rightarrow> senv" where
  "sclose_map g (SVar \<beta>) = (case g \<beta> of Some i \<Rightarrow> SBnd i | None \<Rightarrow> SVar \<beta>)"
| "sclose_map g (SBnd j) = SBnd j"
| "sclose_map g (SEnv e) = SEnv (sclose_map_env g e)"
| "sclose_map g (SFun s t) = SFun (sclose_map g s) (sclose_map g t)"
| "sclose_map_env g (SE m \<rho>) = SE (fmmap (sclose_map g) m) \<rho>"

abbreviation sclose :: "tvar \<Rightarrow> nat \<Rightarrow> sty \<Rightarrow> sty" where
  "sclose \<alpha> i \<equiv> sclose_map [\<alpha> \<mapsto> i]"

definition list_index :: "tvar list \<Rightarrow> tvar \<rightharpoonup> nat" where
  "list_index \<alpha>s = map_of (zip \<alpha>s [0..<length \<alpha>s])"

definition sforall :: "tvar list \<Rightarrow> ty \<Rightarrow> sty" where
  "sforall \<alpha>s A = sclose_map (list_index \<alpha>s) (smono A)"

text \<open>The substitution of \<open>f i\<close> for each variable \<open>\<beta>\<close> with \<open>g \<beta> = Some i\<close>.  For
  \<open>g = list_index \<alpha>s\<close> it is \<open>[\<alpha>\<^sub>1 := A\<^sub>1, \<dots>, \<alpha>\<^sub>n := A\<^sub>n]\<close> with \<open>A\<^sub>i = f i\<close>.\<close>

definition map_subst :: "(tvar \<rightharpoonup> nat) \<Rightarrow> (nat \<Rightarrow> ty) \<Rightarrow> subst" where
  "map_subst g f = (\<lambda>\<beta>. case g \<beta> of Some i \<Rightarrow> f i | None \<Rightarrow> TVar \<beta>, \<lambda>\<rho>. Env fmempty \<rho>)"

lemma map_subst_simps [simp]:
  "fst (map_subst g f) \<beta> = (case g \<beta> of Some i \<Rightarrow> f i | None \<Rightarrow> TVar \<beta>)"
  "snd (map_subst g f) \<rho> = Env fmempty \<rho>"
  by (simp_all add: map_subst_def)

lemma sinst_sclose_map: "sinst f (sclose_map g (smono A)) = tsubst (map_subst g f) A"
  and sinst_env_sclose_map:
    "sinst_env f (sclose_map_env g (smono_env E)) = esubst (map_subst g f) E"
proof (induction A and E)
  case (TVar \<beta>)
  then show ?case by (simp split: option.split)
next
  case (Env m \<rho>)
  have "fmmap (\<lambda>A. sinst f (sclose_map g (smono A))) m = fmmap (tsubst (map_subst g f)) m"
    by (rule fmap.map_cong0) (simp add: Env.IH)
  then show ?case by (simp add: fmap.map_comp o_def)
qed simp_all

lemma sinst_sforall: "sinst f (sforall \<alpha>s A) = tsubst (map_subst (list_index \<alpha>s) f) A"
  by (simp add: sforall_def sinst_sclose_map)

lemmas Definition_7 = sforall_def sinst.simps sinst_sforall

subsection \<open>Definition 9: united polytypes\<close>

text \<open>The united polytypes are the general polytypes and the environment polytypes.  The two
  classes are not disjoint (note G11): an environment monotype is both a general monotype
  and an environment polytype, and it is one element of the union.  \<open>ucanon\<close> maps the two
  representations of such an element to one of them (the environment polytype), and keeps
  every other united polytype.  Two united polytypes are the same element of the union iff
  their images under \<open>ucanon\<close> are equal (\<open>ucanon_eq_iff\<close>).\<close>

datatype (plugins del: "quickcheck") upoly = UGen sty | UEnv envpoly

fun ucanon :: "upoly \<Rightarrow> upoly" where
  "ucanon (UGen (SEnv (SE m \<rho>))) =
     (if sbnd_env (SE m \<rho>) = {} then UEnv (EP m \<rho>) else UGen (SEnv (SE m \<rho>)))"
| "ucanon (UGen \<sigma>) = UGen \<sigma>"
| "ucanon (UEnv \<Gamma>) = UEnv \<Gamma>"

lemma ucanon_idem [simp]: "ucanon (ucanon \<A>) = ucanon \<A>"
  by (induction \<A> rule: ucanon.induct) auto

lemma sbnd_env_fmmap_smono [simp]: "sbnd_env (SE (fmmap smono m) \<rho>) = {}"
  using sbnd_env_smono[of "Env m \<rho>"] by simp

lemma ucanon_smono_env [simp]: "ucanon (UGen (SEnv (smono_env E))) = UEnv (ep_mono E)"
  and ucanon_ep_mono [simp]: "ucanon (UEnv (ep_mono E)) = UEnv (ep_mono E)"
  by (cases E; simp)+

lemma inj_smono: "inj smono"
  by (rule injI) simp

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
      case (1 m \<rho>)
      with that have "sbnd_env (SE m \<rho>) = {}" by (auto split: if_splits)
      then obtain E where "SE m \<rho> = smono_env E"
        using sbnd_env_empty_iff by blast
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

primrec Ftv_u :: "upoly \<Rightarrow> tvar set" where
  "Ftv_u (UGen \<sigma>) = Ftv \<sigma>"
| "Ftv_u (UEnv \<Gamma>) = Ftv_ep \<Gamma>"

primrec Etv_u :: "upoly \<Rightarrow> evar set" where
  "Etv_u (UGen \<sigma>) = Etv \<sigma>"
| "Etv_u (UEnv \<Gamma>) = Etv_ep \<Gamma>"

lemma Ftv_u_ucanon [simp]: "Ftv_u (ucanon \<A>) = Ftv_u \<A>"
  and Etv_u_ucanon [simp]: "Etv_u (ucanon \<A>) = Etv_u \<A>"
  by (induction \<A> rule: ucanon.induct; simp)+

lemmas Definition_9 = upoly.distinct ucanon_eq_iff

lemmas Definition_10 = Ftv.simps Ftv_env.simps Ftv_ep.simps Ftv_u.simps

lemmas Definition_13 = Etv.simps Etv_env.simps Etv_ep.simps Etv_u.simps

subsection \<open>Definition 11: type substitutions on polytypes\<close>

text \<open>A type substitution acts on the free type variables of a scheme; the bound indices are
  untouched.  For an environment scheme or an environment polytype with row variable \<open>\<rho>\<close>,
  the bindings of \<open>\<rho>\<theta>\<close> are added (as monotypes) and the row variable becomes that of \<open>\<rho>\<theta>\<close>,
  as for monotypes in the base session.\<close>

primrec ssubst :: "subst \<Rightarrow> sty \<Rightarrow> sty" and ssubst_env :: "subst \<Rightarrow> senv \<Rightarrow> senv" where
  "ssubst \<theta> (SVar \<alpha>) = smono (fst \<theta> \<alpha>)"
| "ssubst \<theta> (SBnd i) = SBnd i"
| "ssubst \<theta> (SEnv e) = SEnv (ssubst_env \<theta> e)"
| "ssubst \<theta> (SFun s t) = SFun (ssubst \<theta> s) (ssubst \<theta> t)"
| "ssubst_env \<theta> (SE m \<rho>) =
     SE (fmmap (ssubst \<theta>) m ++\<^sub>f fmmap smono (ebinds (snd \<theta> \<rho>))) (erow (snd \<theta> \<rho>))"

primrec epsubst :: "subst \<Rightarrow> envpoly \<Rightarrow> envpoly" where
  "epsubst \<theta> (EP m \<rho>) = EP (fmmap (ssubst \<theta>) m ++\<^sub>f fmmap smono (ebinds (snd \<theta> \<rho>))) (erow (snd \<theta> \<rho>))"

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

text \<open>Substitution commutes with instantiation: an instance of \<open>\<sigma>\<theta>\<close> by the images under \<open>\<theta>\<close>
  of \<open>f\<close> is the image under \<open>\<theta>\<close> of an instance of \<open>\<sigma>\<close>.\<close>

lemma sinst_ssubst: "sinst (\<lambda>i. tsubst \<theta> (f i)) (ssubst \<theta> \<sigma>) = tsubst \<theta> (sinst f \<sigma>)"
  and sinst_env_ssubst: "sinst_env (\<lambda>i. tsubst \<theta> (f i)) (ssubst_env \<theta> e) = esubst \<theta> (sinst_env f e)"
proof (induction \<sigma> and e)
  case (SE m \<rho>)
  have "fmmap (\<lambda>s. sinst (\<lambda>i. tsubst \<theta> (f i)) (ssubst \<theta> s)) m = fmmap (\<lambda>s. tsubst \<theta> (sinst f s)) m"
    by (rule fmap.map_cong0) (simp add: SE.IH)
  then show ?case by (simp add: fmap.map_comp o_def fmap.map_ident[unfolded id_def])
qed simp_all

text \<open>Note G12: for a valid substitution and a valid environment polytype, the bindings added
  from \<open>\<rho>\<theta>\<close> are for other variables, and the result is again a valid environment polytype.\<close>

lemma epsubst_disjoint:
  assumes "valid_subst \<theta>" and "valid_ep \<Gamma>"
  shows "epdom \<Gamma> |\<inter>| edom (snd \<theta> (eprow \<Gamma>)) = {||}"
proof (cases \<Gamma>)
  case (EP m \<rho>)
  have "fmdom m |\<subseteq>| pvar \<rho>"
    using assms(2) EP by simp
  moreover have "edom (snd \<theta> \<rho>) |\<inter>| pvar \<rho> = {||}"
    using assms(1) by (rule valid_substD)
  ultimately show ?thesis using EP by auto
qed

lemma valid_ssubst: "valid_subst \<theta> \<Longrightarrow> valid_sty \<sigma> \<Longrightarrow> valid_sty (ssubst \<theta> \<sigma>)"
  and valid_ssubst_env: "valid_subst \<theta> \<Longrightarrow> valid_senv e \<Longrightarrow> valid_senv (ssubst_env \<theta> e)"
proof (induction \<sigma> and e)
  case (SVar \<alpha>)
  then show ?case by (simp add: valid_substD(1))
next
  case (SE m \<rho>)
  have row: "valid_env (snd \<theta> \<rho>)" "pvar \<rho> |\<subseteq>| pvar (erow (snd \<theta> \<rho>))"
    and cond3: "edom (snd \<theta> \<rho>) |\<subseteq>| pvar (erow (snd \<theta> \<rho>))"
    using SE.prems(1) by (simp_all add: valid_substD valid_subst_cond3)
  have "fmdom m |\<subseteq>| pvar (erow (snd \<theta> \<rho>))"
    using SE.prems(2) row(2) by auto
  moreover have "valid_sty s"
    if "fmlookup (fmmap (ssubst \<theta>) m ++\<^sub>f fmmap smono (ebinds (snd \<theta> \<rho>))) x = Some s" for x s
  proof (cases "x |\<in>| edom (snd \<theta> \<rho>)")
    case True
    with that obtain A where "elookup (snd \<theta> \<rho>) x = Some A" "s = smono A"
      by (auto simp flip: fmdom_ebinds fmlookup_ebinds)
    moreover have "valid_env (snd \<theta> \<rho>)" by (fact row(1))
    ultimately show ?thesis
      by (cases "snd \<theta> \<rho>") auto
  next
    case False
    with that obtain t where "fmlookup m x = Some t" "s = ssubst \<theta> t"
      by (auto simp flip: fmdom_ebinds fmlookup_ebinds)
    then show ?thesis
      using SE.IH SE.prems by (auto intro: fmranI simp: fmran'_alt_def)
  qed
  ultimately show ?case
    using cond3 by (auto simp flip: fmdom_ebinds)
qed simp_all

lemma valid_epsubst: "valid_subst \<theta> \<Longrightarrow> valid_ep \<Gamma> \<Longrightarrow> valid_ep (epsubst \<theta> \<Gamma>)"
proof (cases \<Gamma>)
  case (EP m \<rho>)
  assume v: "valid_subst \<theta>" "valid_ep \<Gamma>"
  have "valid_senv (ssubst_env \<theta> (SE m \<rho>))"
    using v EP by (intro valid_ssubst_env) auto
  then show ?thesis using EP by simp
qed

text \<open>The example after Definition 11: \<open>(\<forall>\<alpha>.{x : \<alpha> \<rightarrow> \<beta>}\<rho>)[\<beta> := \<alpha> \<rightarrow> \<alpha>] \<equiv> \<forall>\<alpha>'.{x : \<alpha>' \<rightarrow> \<alpha> \<rightarrow> \<alpha>}\<rho>\<close>.
  The bound variable is the index 0, so the free \<open>\<alpha>\<close> that the substitution brings in is not
  captured.  The condition \<open>\<alpha> \<noteq> \<beta>\<close> of the example is built into the representation (in the
  scheme, \<open>\<beta>\<close> is free and the bound \<open>\<alpha>\<close> is an index), so the lemma needs no assumption.\<close>

lemma example_3_2_subst:
  "ssubst (tsingle \<beta> (TVar \<alpha> \<rightarrow> TVar \<alpha>)) (SEnv (SE (fmupd x (SFun (SBnd 0) (SVar \<beta>)) fmempty) \<rho>))
    = SEnv (SE (fmupd x (SFun (SBnd 0) (SFun (SVar \<alpha>) (SVar \<alpha>))) fmempty) \<rho>)"
  by (simp add: tsingle_def fmmap_fmupd)

lemma example_3_2_subst_Ftv:
  "Ftv (SEnv (SE (fmupd x (SFun (SBnd 0) (SFun (SVar \<alpha>) (SVar \<alpha>))) fmempty) \<rho>)) = {\<alpha>}"
  by (simp add: fmmap_fmupd fmran_fmupd_new)


subsection \<open>Definition 12: vector notation\<close>

text \<open>\<open>\<forall>\<alpha>\<^sub>1\<dots>\<forall>\<alpha>\<^sub>n.A\<close> is \<open>sforall [\<alpha>\<^sub>1, \<dots>, \<alpha>\<^sub>n] A\<close>, the substitution \<open>[\<alpha>\<^sub>1 := A\<^sub>1, \<dots>, \<alpha>\<^sub>n := A\<^sub>n]\<close>
  is \<open>map_subst (list_index [\<alpha>\<^sub>1, \<dots>, \<alpha>\<^sub>n]) f\<close> with \<open>A\<^sub>i = f i\<close> (both from the subsection on
  Definition 7), and \<open>{x\<^sub>1:A\<^sub>1}\<cdots>{x\<^sub>n:A\<^sub>n}\<rho>\<close> is \<open>env_of [(x\<^sub>1, A\<^sub>1), \<dots>, (x\<^sub>n, A\<^sub>n)] \<rho>\<close> (theory
  \<open>Types\<close> of the base session).\<close>

lemmas Definition_12 = sforall_def list_index_def map_subst_def env_of.simps

subsection \<open>Definition 14: the variables of a substitution\<close>

text \<open>\<open>var(\<theta>)\<close> consists of the domain of \<open>\<theta>\<close> and the free general and environment type
  variables of the images of the domain.  The set \<open>ftv\<close> of the base session contains both
  kinds of variables, so it is \<open>Ftv \<union> Etv\<close> (\<open>Ftv_smono\<close>, \<open>Etv_smono\<close>).\<close>

definition svar :: "subst \<Rightarrow> (tvar + evar) set" where
  "svar \<theta> = sdom \<theta> \<union> (\<Union>v \<in> sdom \<theta>. ftv (vimg \<theta> v))"

lemma sdom_subset_svar: "sdom \<theta> \<subseteq> svar \<theta>"
  by (simp add: svar_def)

lemma ftv_vimg_subset_svar: "v \<in> sdom \<theta> \<Longrightarrow> ftv (vimg \<theta> v) \<subseteq> svar \<theta>"
  by (auto simp: svar_def)

lemmas Definition_14 = svar_def

subsection \<open>Definition 15: positive and negative restriction\<close>

text \<open>The positive restriction \<open>(\<theta> | \<V>)\<close> is \<open>srestrict \<theta> \<V>\<close> of the base session.  Its domain is
  \<open>dom \<theta> \<inter> \<V>\<close> (note G13), and it agrees with \<open>\<theta>\<close> on \<open>\<V>\<close>.  The negative restriction
  \<open>(\<theta>\<setminus>\<V>)\<close> is \<open>(\<theta> | (dom \<theta> - \<V>))\<close>.\<close>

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

text \<open>Formalization only: basic properties of opening, closing, instantiating, renaming and
  substituting schemes, for the later sections.

  From here on, the sets \<open>sbnd_env\<close>, \<open>Ftv_env\<close>, \<open>Etv_env\<close>, \<open>Ftv_ep\<close> and \<open>Etv_ep\<close> of an
  environment scheme or polytype are simplified to unions over the range \<open>fmran'\<close> of its
  bindings (\<open>Ftv_env_SE\<close> and the others), so that the simplifier can use induction
  hypotheses about the bindings.\<close>

lemma fmlookup_fmmap_all [simp]:
  "(\<forall>x s. fmlookup (fmmap f m) x = Some s \<longrightarrow> P s) \<longleftrightarrow> (\<forall>x s. fmlookup m x = Some s \<longrightarrow> P (f s))"
  by auto

lemma all_fmlookup_map_iff [simp]:
  "(\<forall>x s. (\<exists>z. fmlookup m x = Some z \<and> f z = s) \<longrightarrow> P s) \<longleftrightarrow> (\<forall>x z. fmlookup m x = Some z \<longrightarrow> P (f z))"
  by blast

lemma elookup_None_iff: "elookup E x = None \<longleftrightarrow> x |\<notin>| edom E"
  by (cases E) (auto intro: fmdom_notI)

lemma sbnd_env_SE [simp]: "sbnd_env (SE m \<rho>) = (\<Union>s \<in> fmran' m. sbnd s)"
  by (simp add: fmran'_alt_def)

lemma Ftv_env_SE [simp]: "Ftv_env (SE m \<rho>) = (\<Union>s \<in> fmran' m. Ftv s)"
  by (simp add: fmran'_alt_def)

lemma Etv_env_SE [simp]: "Etv_env (SE m \<rho>) = insert \<rho> (\<Union>s \<in> fmran' m. Etv s)"
  by (simp add: fmran'_alt_def)

lemma Ftv_ep_EP [simp]: "Ftv_ep (EP m \<rho>) = (\<Union>s \<in> fmran' m. Ftv s)"
  by (simp add: fmran'_alt_def)

lemma Etv_ep_EP [simp]: "Etv_ep (EP m \<rho>) = insert \<rho> (\<Union>s \<in> fmran' m. Etv s)"
  by (simp add: fmran'_alt_def)

declare sbnd_env.simps [simp del] Ftv_env.simps [simp del] Etv_env.simps [simp del]
  Ftv_ep.simps [simp del] Etv_ep.simps [simp del]

lemma sbnd_env_iff: "i \<in> sbnd_env (SE m \<rho>) \<longleftrightarrow> (\<exists>x s. fmlookup m x = Some s \<and> i \<in> sbnd s)"
  unfolding sbnd_env_SE Ftv_env_SE Etv_env_SE Ftv_ep_EP Etv_ep_EP UN_iff insert_iff Bex_def
    fmlookup_ran'_iff by blast

lemma Ftv_env_iff: "\<alpha> \<in> Ftv_env (SE m \<rho>) \<longleftrightarrow> (\<exists>x s. fmlookup m x = Some s \<and> \<alpha> \<in> Ftv s)"
  unfolding sbnd_env_SE Ftv_env_SE Etv_env_SE Ftv_ep_EP Etv_ep_EP UN_iff insert_iff Bex_def
    fmlookup_ran'_iff by blast

lemma Etv_env_iff:
  "\<beta> \<in> Etv_env (SE m \<rho>) \<longleftrightarrow> \<beta> = \<rho> \<or> (\<exists>x s. fmlookup m x = Some s \<and> \<beta> \<in> Etv s)"
  unfolding sbnd_env_SE Ftv_env_SE Etv_env_SE Ftv_ep_EP Etv_ep_EP UN_iff insert_iff Bex_def
    fmlookup_ran'_iff by blast

lemma Ftv_ep_iff: "\<alpha> \<in> Ftv_ep (EP m \<rho>) \<longleftrightarrow> (\<exists>x s. fmlookup m x = Some s \<and> \<alpha> \<in> Ftv s)"
  unfolding sbnd_env_SE Ftv_env_SE Etv_env_SE Ftv_ep_EP Etv_ep_EP UN_iff insert_iff Bex_def
    fmlookup_ran'_iff by blast

lemma Etv_ep_iff:
  "\<beta> \<in> Etv_ep (EP m \<rho>) \<longleftrightarrow> \<beta> = \<rho> \<or> (\<exists>x s. fmlookup m x = Some s \<and> \<beta> \<in> Etv s)"
  unfolding sbnd_env_SE Ftv_env_SE Etv_env_SE Ftv_ep_EP Etv_ep_EP UN_iff insert_iff Bex_def
    fmlookup_ran'_iff by blast

text \<open>\<open>sftv\<close> is the set of the free general and environment type variables of a scheme, the
  extended \<open>Ftv\<close> of the Note at the beginning of Section 5; for monotypes it is the set \<open>ftv\<close>
  of the base session (\<open>sftv_smono\<close>).\<close>

definition sftv :: "sty \<Rightarrow> (tvar + evar) set" where
  "sftv \<sigma> = Inl ` Ftv \<sigma> \<union> Inr ` Etv \<sigma>"

definition sftv_env :: "senv \<Rightarrow> (tvar + evar) set" where
  "sftv_env e = Inl ` Ftv_env e \<union> Inr ` Etv_env e"

definition sftv_ep :: "envpoly \<Rightarrow> (tvar + evar) set" where
  "sftv_ep \<Gamma> = Inl ` Ftv_ep \<Gamma> \<union> Inr ` Etv_ep \<Gamma>"

lemma Inl_in_sftv [simp]: "Inl \<alpha> \<in> sftv \<sigma> \<longleftrightarrow> \<alpha> \<in> Ftv \<sigma>"
  and Inr_in_sftv [simp]: "Inr \<rho> \<in> sftv \<sigma> \<longleftrightarrow> \<rho> \<in> Etv \<sigma>"
  and Inl_in_sftv_env [simp]: "Inl \<alpha> \<in> sftv_env e \<longleftrightarrow> \<alpha> \<in> Ftv_env e"
  and Inr_in_sftv_env [simp]: "Inr \<rho> \<in> sftv_env e \<longleftrightarrow> \<rho> \<in> Etv_env e"
  and Inl_in_sftv_ep [simp]: "Inl \<alpha> \<in> sftv_ep \<Gamma> \<longleftrightarrow> \<alpha> \<in> Ftv_ep \<Gamma>"
  and Inr_in_sftv_ep [simp]: "Inr \<rho> \<in> sftv_ep \<Gamma> \<longleftrightarrow> \<rho> \<in> Etv_ep \<Gamma>"
  by (auto simp: sftv_def sftv_env_def sftv_ep_def)

lemma sftv_eqI:
  fixes A B :: "(tvar + evar) set"
  assumes "\<And>\<alpha>. Inl \<alpha> \<in> A \<longleftrightarrow> Inl \<alpha> \<in> B" and "\<And>\<rho>. Inr \<rho> \<in> A \<longleftrightarrow> Inr \<rho> \<in> B"
  shows "A = B"
proof (rule set_eqI)
  fix v :: "tvar + evar"
  show "v \<in> A \<longleftrightarrow> v \<in> B" using assms by (cases v) simp_all
qed

lemma sftv_simps [simp]:
  "sftv (SVar \<alpha>) = {Inl \<alpha>}"
  "sftv (SBnd i) = {}"
  "sftv (SEnv e) = sftv_env e"
  "sftv (SFun s t) = sftv s \<union> sftv t"
  "sftv_env (SE m \<rho>) = insert (Inr \<rho>) (\<Union>s \<in> fmran' m. sftv s)"
  by (auto simp: sftv_def sftv_env_def)

lemma sftv_ep_EP [simp]: "sftv_ep (EP m \<rho>) = insert (Inr \<rho>) (\<Union>s \<in> fmran' m. sftv s)"
  by (auto simp: sftv_def sftv_ep_def)

lemma sftv_smono [simp]: "sftv (smono A) = ftv A"
  and sftv_env_smono [simp]: "sftv_env (smono_env E) = ftv_env E"
  by (rule sftv_eqI; simp add: Ftv_smono Etv_smono Ftv_env_smono Etv_env_smono)+

lemma finite_Ftv [simp]: "finite (Ftv \<sigma>)" and finite_Ftv_env [simp]: "finite (Ftv_env e)"
  by (induction \<sigma> and e) (auto simp: fmran'_alt_def)

lemma finite_Etv [simp]: "finite (Etv \<sigma>)" and finite_Etv_env [simp]: "finite (Etv_env e)"
  by (induction \<sigma> and e) (auto simp: fmran'_alt_def)

lemma finite_sbnd [simp]: "finite (sbnd \<sigma>)" and finite_sbnd_env [simp]: "finite (sbnd_env e)"
  by (induction \<sigma> and e) (auto simp: fmran'_alt_def)

lemma finite_sftv [simp]: "finite (sftv \<sigma>)"
  by (simp add: sftv_def)

lemma finite_sftv_env [simp]: "finite (sftv_env e)"
  by (simp add: sftv_env_def)

lemma finite_Ftv_ep [simp]: "finite (Ftv_ep \<Gamma>)"
  by (cases \<Gamma>) (auto simp: fmran'_alt_def)

lemma finite_Etv_ep [simp]: "finite (Etv_ep \<Gamma>)"
  by (cases \<Gamma>) (auto simp: fmran'_alt_def)

lemma finite_sftv_ep [simp]: "finite (sftv_ep \<Gamma>)"
  by (simp add: sftv_ep_def)

subsubsection \<open>Opening a bound index\<close>

lemma sinst_sopen: "sinst f (sopen i A \<sigma>) = sinst (f(i := A)) \<sigma>"
  and sinst_env_sopen: "sinst_env f (sopen_env i A e) = sinst_env (f(i := A)) e"
proof (induction \<sigma> and e)
  case (SE m \<rho>)
  have "fmmap (\<lambda>s. sinst f (sopen i A s)) m = fmmap (sinst (f(i := A))) m"
  proof (rule fmap.map_cong0)
    fix s
    assume "s \<in> fmran' m"
    then show "sinst f (sopen i A s) = sinst (f(i := A)) s"
      by (rule SE.IH)
  qed
  then show ?case by (simp only: sopen_env.simps sinst_env.simps fmap.map_comp o_def)
qed simp_all

lemma sbnd_sopen [simp]: "sbnd (sopen i A \<sigma>) = sbnd \<sigma> - {i}"
  and sbnd_env_sopen [simp]: "sbnd_env (sopen_env i A e) = sbnd_env e - {i}"
  by (induction \<sigma> and e) (auto cong: SUP_cong_simp)

lemma Ftv_sopen: "Ftv (sopen i A \<sigma>) = Ftv \<sigma> \<union> (if i \<in> sbnd \<sigma> then Ftv (smono A) else {})"
  and Ftv_env_sopen:
    "Ftv_env (sopen_env i A e) = Ftv_env e \<union> (if i \<in> sbnd_env e then Ftv (smono A) else {})"
  by (induction \<sigma> and e) (auto cong: SUP_cong_simp split: if_splits)

lemma Etv_sopen: "Etv (sopen i A \<sigma>) = Etv \<sigma> \<union> (if i \<in> sbnd \<sigma> then Etv (smono A) else {})"
  and Etv_env_sopen:
    "Etv_env (sopen_env i A e) = Etv_env e \<union> (if i \<in> sbnd_env e then Etv (smono A) else {})"
  by (induction \<sigma> and e) (auto cong: SUP_cong_simp split: if_splits)

lemma sopen_idle: "i \<notin> sbnd \<sigma> \<Longrightarrow> sopen i A \<sigma> = \<sigma>"
  and sopen_env_idle: "i \<notin> sbnd_env e \<Longrightarrow> sopen_env i A e = e"
proof (induction \<sigma> and e)
  case (SE m \<rho>)
  have "fmmap (sopen i A) m = m"
  proof (rule fmap.map_ident_strong)
    fix s
    assume s: "s \<in> fmran' m"
    with SE.prems have "i \<notin> sbnd s" by auto
    with s show "sopen i A s = s" by (rule SE.IH)
  qed
  then show ?case by simp
qed auto

lemma valid_sopen: "valid_sty \<sigma> \<Longrightarrow> valid_ty A \<Longrightarrow> valid_sty (sopen i A \<sigma>)"
  and valid_sopen_env: "valid_senv e \<Longrightarrow> valid_ty A \<Longrightarrow> valid_senv (sopen_env i A e)"
proof (induction \<sigma> and e)
  case (SE m \<rho>)
  then show ?case by (auto intro: fmran'I)
qed simp_all

subsubsection \<open>Closing free type variables\<close>

lemma sinst_sclose_map_ssubst: "sinst f (sclose_map g \<sigma>) = sinst f (ssubst (map_subst g f) \<sigma>)"
  and sinst_env_sclose_map_ssubst:
    "sinst_env f (sclose_map_env g e) = sinst_env f (ssubst_env (map_subst g f) e)"
proof (induction \<sigma> and e)
  case (SVar \<beta>)
  then show ?case by (simp split: option.split)
next
  case (SE m \<rho>)
  have "fmmap (\<lambda>s. sinst f (sclose_map g s)) m = fmmap (\<lambda>s. sinst f (ssubst (map_subst g f) s)) m"
  proof (rule fmap.map_cong0)
    fix s
    assume "s \<in> fmran' m"
    then show "sinst f (sclose_map g s) = sinst f (ssubst (map_subst g f) s)"
      by (rule SE.IH)
  qed
  then show ?case by (simp add: fmap.map_comp o_def map_subst_def)
qed simp_all

lemma map_subst_single [simp]: "map_subst [\<alpha> \<mapsto> i] f = tsingle \<alpha> (f i)"
  by (simp add: map_subst_def tsingle_def fun_eq_iff)

lemma sinst_sclose: "sinst f (sclose \<alpha> i \<sigma>) = sinst f (ssubst (tsingle \<alpha> (f i)) \<sigma>)"
  by (simp add: sinst_sclose_map_ssubst)

lemma sbnd_sclose_map: "sbnd (sclose_map g \<sigma>) = sbnd \<sigma> \<union> {i. \<exists>\<beta> \<in> Ftv \<sigma>. g \<beta> = Some i}"
  and sbnd_env_sclose_map:
    "sbnd_env (sclose_map_env g e) = sbnd_env e \<union> {i. \<exists>\<beta> \<in> Ftv_env e. g \<beta> = Some i}"
  by (induction \<sigma> and e) (auto cong: SUP_cong_simp split: option.splits)

lemma Ftv_sclose_map [simp]: "Ftv (sclose_map g \<sigma>) = Ftv \<sigma> - dom g"
  and Ftv_env_sclose_map [simp]: "Ftv_env (sclose_map_env g e) = Ftv_env e - dom g"
  by (induction \<sigma> and e) (auto cong: SUP_cong_simp split: option.splits)

lemma Etv_sclose_map [simp]: "Etv (sclose_map g \<sigma>) = Etv \<sigma>"
  and Etv_env_sclose_map [simp]: "Etv_env (sclose_map_env g e) = Etv_env e"
  by (induction \<sigma> and e) (auto cong: SUP_cong_simp split: option.splits)

lemma valid_sclose_map [simp]: "valid_sty (sclose_map g \<sigma>) \<longleftrightarrow> valid_sty \<sigma>"
  and valid_sclose_map_env [simp]: "valid_senv (sclose_map_env g e) \<longleftrightarrow> valid_senv e"
proof (induction \<sigma> and e)
  case (SVar \<beta>)
  then show ?case by (simp split: option.split)
next
  case (SE m \<rho>)
  have IH: "valid_sty (sclose_map g s) \<longleftrightarrow> valid_sty s" if "fmlookup m x = Some s" for x s
    using SE.IH[OF fmran'I[OF that]] .
  then have "(\<forall>x s. fmlookup m x = Some s \<longrightarrow> valid_sty (sclose_map g s)) \<longleftrightarrow>
      (\<forall>x s. fmlookup m x = Some s \<longrightarrow> valid_sty s)"
    by blast
  then show ?case
    by simp
qed simp_all

lemma sclose_map_idle: "(\<And>\<beta>. \<beta> \<in> Ftv \<sigma> \<Longrightarrow> g \<beta> = None) \<Longrightarrow> sclose_map g \<sigma> = \<sigma>"
  and sclose_map_env_idle: "(\<And>\<beta>. \<beta> \<in> Ftv_env e \<Longrightarrow> g \<beta> = None) \<Longrightarrow> sclose_map_env g e = e"
proof (induction \<sigma> and e)
  case (SE m \<rho>)
  have "fmmap (sclose_map g) m = m"
  proof (rule fmap.map_ident_strong)
    fix s
    assume s: "s \<in> fmran' m"
    show "sclose_map g s = s"
      by (rule SE.IH[OF s]) (use s SE.prems in auto)
  qed
  then show ?case by simp
qed auto

lemma sopen_sclose: "i \<notin> sbnd \<sigma> \<Longrightarrow> sopen i A (sclose \<alpha> i \<sigma>) = ssubst (tsingle \<alpha> A) \<sigma>"
  and sopen_env_sclose:
    "i \<notin> sbnd_env e \<Longrightarrow> sopen_env i A (sclose_map_env [\<alpha> \<mapsto> i] e) = ssubst_env (tsingle \<alpha> A) e"
proof (induction \<sigma> and e)
  case (SE m \<rho>)
  have "fmmap (\<lambda>s. sopen i A (sclose \<alpha> i s)) m = fmmap (ssubst (tsingle \<alpha> A)) m"
  proof (rule fmap.map_cong0)
    fix s
    assume s: "s \<in> fmran' m"
    show "sopen i A (sclose \<alpha> i s) = ssubst (tsingle \<alpha> A) s"
      by (rule SE.IH[OF s]) (use s SE.prems in auto)
  qed
  then show ?case by (simp add: fmap.map_comp o_def tsingle_def fun_upd_def)
qed (auto simp: tsingle_def)

text \<open>Closing the fresh type variables of an instance gives the scheme back: if the indices of
  \<open>\<sigma>\<close> are instantiated by the type variables \<open>h i\<close>, and \<open>g\<close> maps each \<open>h i\<close> back to \<open>i\<close> and no
  free type variable of \<open>\<sigma>\<close> to an index, then \<open>g\<close> closes the instance to \<open>\<sigma>\<close>.\<close>

lemma sclose_map_sinst_fresh:
  "(\<And>i. i \<in> sbnd \<sigma> \<Longrightarrow> g (h i) = Some i) \<Longrightarrow> (\<And>\<beta>. \<beta> \<in> Ftv \<sigma> \<Longrightarrow> g \<beta> = None) \<Longrightarrow>
    sclose_map g (smono (sinst (\<lambda>i. TVar (h i)) \<sigma>)) = \<sigma>"
  and sclose_map_env_sinst_fresh:
  "(\<And>i. i \<in> sbnd_env e \<Longrightarrow> g (h i) = Some i) \<Longrightarrow> (\<And>\<beta>. \<beta> \<in> Ftv_env e \<Longrightarrow> g \<beta> = None) \<Longrightarrow>
    sclose_map_env g (smono_env (sinst_env (\<lambda>i. TVar (h i)) e)) = e"
proof (induction \<sigma> and e)
  case (SE m \<rho>)
  have "fmmap (\<lambda>s. sclose_map g (smono (sinst (\<lambda>i. TVar (h i)) s))) m = m"
  proof (rule fmap.map_ident_strong)
    fix s
    assume s: "s \<in> fmran' m"
    show "sclose_map g (smono (sinst (\<lambda>i. TVar (h i)) s)) = s"
      by (rule SE.IH[OF s]) (use s SE.prems in auto)
  qed
  then show ?case by (simp add: fmap.map_comp o_def)
qed auto

subsubsection \<open>Substitution\<close>

lemma fst_scomp [simp]: "fst (\<theta> \<circ>\<^sub>s \<tau>) \<alpha> = tsubst \<tau> (fst \<theta> \<alpha>)"
  and snd_scomp [simp]: "snd (\<theta> \<circ>\<^sub>s \<tau>) \<rho> = esubst \<tau> (snd \<theta> \<rho>)"
  by (simp_all add: scomp_def)

lemma ssubst_id [simp]: "ssubst id_subst \<sigma> = \<sigma>"
  and ssubst_env_id [simp]: "ssubst_env id_subst e = e"
proof (induction \<sigma> and e)
  case (SE m \<rho>)
  have "fmmap (ssubst id_subst) m = m"
    by (rule fmap.map_ident_strong) (rule SE.IH)
  then show ?case by (simp add: id_subst_def)
qed (simp_all add: id_subst_def)

lemma epsubst_id [simp]: "epsubst id_subst \<Gamma> = \<Gamma>"
proof (cases \<Gamma>)
  case (EP m \<rho>)
  have "fmmap (ssubst id_subst) m = m"
    by (rule fmap.map_ident_strong) simp
  then show ?thesis using EP by (simp add: id_subst_def)
qed

lemma ssubst_scomp: "ssubst (\<theta> \<circ>\<^sub>s \<tau>) \<sigma> = ssubst \<tau> (ssubst \<theta> \<sigma>)"
  and ssubst_env_scomp: "ssubst_env (\<theta> \<circ>\<^sub>s \<tau>) e = ssubst_env \<tau> (ssubst_env \<theta> e)"
proof (induction \<sigma> and e)
  case (SE m \<rho>)
  have "fmmap (ssubst (\<theta> \<circ>\<^sub>s \<tau>)) m = fmmap (\<lambda>s. ssubst \<tau> (ssubst \<theta> s)) m"
  proof (rule fmap.map_cong0)
    fix s
    assume "s \<in> fmran' m"
    then show "ssubst (\<theta> \<circ>\<^sub>s \<tau>) s = ssubst \<tau> (ssubst \<theta> s)"
      by (rule SE.IH)
  qed
  then show ?case
    by (simp add: ebinds_esubst fmap.map_comp o_def)
qed simp_all

lemma epsubst_scomp: "epsubst (\<theta> \<circ>\<^sub>s \<tau>) \<Gamma> = epsubst \<tau> (epsubst \<theta> \<Gamma>)"
proof (cases \<Gamma>)
  case (EP m \<rho>)
  have "ssubst_env (\<theta> \<circ>\<^sub>s \<tau>) (SE m \<rho>) = ssubst_env \<tau> (ssubst_env \<theta> (SE m \<rho>))"
    by (rule ssubst_env_scomp)
  then show ?thesis using EP by simp
qed

lemma ssubst_cong: "sagree \<theta> \<tau> (sftv \<sigma>) \<Longrightarrow> ssubst \<theta> \<sigma> = ssubst \<tau> \<sigma>"
  and ssubst_env_cong: "sagree \<theta> \<tau> (sftv_env e) \<Longrightarrow> ssubst_env \<theta> e = ssubst_env \<tau> e"
proof (induction \<sigma> and e)
  case (SVar \<alpha>)
  then show ?case by (simp add: sagree_def)
next
  case (SFun s t)
  then show ?case by (auto intro: sagree_mono)
next
  case (SE m \<rho>)
  have "fmmap (ssubst \<theta>) m = fmmap (ssubst \<tau>) m"
  proof (rule fmap.map_cong0)
    fix s
    assume s: "s \<in> fmran' m"
    then have "sftv s \<subseteq> sftv_env (SE m \<rho>)"
      by auto
    then show "ssubst \<theta> s = ssubst \<tau> s"
      using SE.IH[OF s] SE.prems by (auto intro: sagree_mono)
  qed
  moreover have "snd \<theta> \<rho> = snd \<tau> \<rho>"
    using SE.prems by (simp add: sagree_def)
  ultimately show ?case by simp
qed simp_all

lemma ssubst_idle: "sdom \<theta> \<inter> sftv \<sigma> = {} \<Longrightarrow> ssubst \<theta> \<sigma> = \<sigma>"
  using ssubst_cong[of \<theta> id_subst \<sigma>] by (simp add: sagree_id_subst_iff)

lemma ssubst_env_idle: "sdom \<theta> \<inter> sftv_env e = {} \<Longrightarrow> ssubst_env \<theta> e = e"
  using ssubst_env_cong[of \<theta> id_subst e] by (simp add: sagree_id_subst_iff)

lemma fmlookup_ssubst_binds:
  "fmlookup (fmmap (ssubst \<theta>) m ++\<^sub>f fmmap smono (ebinds (snd \<theta> \<rho>))) x =
    (case elookup (snd \<theta> \<rho>) x of Some A \<Rightarrow> Some (smono A) | None \<Rightarrow> map_option (ssubst \<theta>) (fmlookup m x))"
proof (cases "elookup (snd \<theta> \<rho>) x")
  case None
  then have "x |\<notin>| edom (snd \<theta> \<rho>)" by (simp add: elookup_None_iff)
  with None show ?thesis by simp
next
  case (Some A)
  then have "x |\<in>| edom (snd \<theta> \<rho>)" using Some elookup_None_iff[of "snd \<theta> \<rho>" x] by auto
  with Some show ?thesis by simp
qed

lemma fmran'_ssubst_binds:
  "s \<in> fmran' (fmmap (ssubst \<theta>) m ++\<^sub>f fmmap smono (ebinds (snd \<theta> \<rho>))) \<longleftrightarrow>
    (\<exists>x A. elookup (snd \<theta> \<rho>) x = Some A \<and> s = smono A) \<or>
    (\<exists>x t. elookup (snd \<theta> \<rho>) x = None \<and> fmlookup m x = Some t \<and> s = ssubst \<theta> t)"
proof
  assume "s \<in> fmran' (fmmap (ssubst \<theta>) m ++\<^sub>f fmmap smono (ebinds (snd \<theta> \<rho>)))"
  then obtain x where x: "fmlookup (fmmap (ssubst \<theta>) m ++\<^sub>f fmmap smono (ebinds (snd \<theta> \<rho>))) x = Some s"
    by (auto simp: fmlookup_ran'_iff)
  show "(\<exists>x A. elookup (snd \<theta> \<rho>) x = Some A \<and> s = smono A) \<or>
    (\<exists>x t. elookup (snd \<theta> \<rho>) x = None \<and> fmlookup m x = Some t \<and> s = ssubst \<theta> t)"
  proof (cases "elookup (snd \<theta> \<rho>) x")
    case None
    with x obtain t where "fmlookup m x = Some t" "s = ssubst \<theta> t"
      unfolding fmlookup_ssubst_binds by auto
    with None show ?thesis by blast
  next
    case (Some A)
    with x have "s = smono A" unfolding fmlookup_ssubst_binds by simp
    with Some show ?thesis by blast
  qed
next
  assume "(\<exists>x A. elookup (snd \<theta> \<rho>) x = Some A \<and> s = smono A) \<or>
    (\<exists>x t. elookup (snd \<theta> \<rho>) x = None \<and> fmlookup m x = Some t \<and> s = ssubst \<theta> t)"
  then show "s \<in> fmran' (fmmap (ssubst \<theta>) m ++\<^sub>f fmmap smono (ebinds (snd \<theta> \<rho>)))"
  proof
    assume "\<exists>x A. elookup (snd \<theta> \<rho>) x = Some A \<and> s = smono A"
    then obtain x A where "elookup (snd \<theta> \<rho>) x = Some A" "s = smono A"
      by blast
    then have "fmlookup (fmmap (ssubst \<theta>) m ++\<^sub>f fmmap smono (ebinds (snd \<theta> \<rho>))) x = Some s"
      unfolding fmlookup_ssubst_binds by simp
    then show ?thesis by (rule fmran'I)
  next
    assume "\<exists>x t. elookup (snd \<theta> \<rho>) x = None \<and> fmlookup m x = Some t \<and> s = ssubst \<theta> t"
    then obtain x t where "elookup (snd \<theta> \<rho>) x = None" "fmlookup m x = Some t" "s = ssubst \<theta> t"
      by blast
    then have "fmlookup (fmmap (ssubst \<theta>) m ++\<^sub>f fmmap smono (ebinds (snd \<theta> \<rho>))) x = Some s"
      unfolding fmlookup_ssubst_binds by simp
    then show ?thesis by (rule fmran'I)
  qed
qed

lemma sbnd_ssubst_subset: "sbnd (ssubst \<theta> \<sigma>) \<subseteq> sbnd \<sigma>"
  and sbnd_env_ssubst_subset: "sbnd_env (ssubst_env \<theta> e) \<subseteq> sbnd_env e"
proof (induction \<sigma> and e)
  case (SE m \<rho>)
  show ?case
  proof
    fix i
    assume "i \<in> sbnd_env (ssubst_env \<theta> (SE m \<rho>))"
    then obtain s where s: "s \<in> fmran' (fmmap (ssubst \<theta>) m ++\<^sub>f fmmap smono (ebinds (snd \<theta> \<rho>)))"
      and i: "i \<in> sbnd s"
      by auto
    from s i obtain x t where "fmlookup m x = Some t" and "s = ssubst \<theta> t"
      unfolding fmran'_ssubst_binds by auto
    with SE.IH[OF fmran'I] i show "i \<in> sbnd_env (SE m \<rho>)"
      by (auto intro: fmran'I)
  qed
qed auto

text \<open>For a valid substitution and a valid scheme, the bindings added from \<open>\<rho>\<theta>\<close> do not hide
  bindings of the scheme (note G12), so the bound indices are kept.\<close>

lemma elookup_subst_none:
  assumes "valid_subst \<theta>" and "x |\<in>| pvar \<rho>"
  shows "elookup (snd \<theta> \<rho>) x = None"
proof -
  have "x |\<notin>| edom (snd \<theta> \<rho>)"
    using valid_substD(3)[OF assms(1), of \<rho>] assms(2) by auto
  then show ?thesis
    by (simp add: fmdom_notD flip: fmlookup_ebinds fmdom_ebinds)
qed

lemma sbnd_ssubst:
  "valid_subst \<theta> \<Longrightarrow> valid_sty \<sigma> \<Longrightarrow> sbnd (ssubst \<theta> \<sigma>) = sbnd \<sigma>"
  and sbnd_env_ssubst:
  "valid_subst \<theta> \<Longrightarrow> valid_senv e \<Longrightarrow> sbnd_env (ssubst_env \<theta> e) = sbnd_env e"
proof (induction \<sigma> and e)
  case (SE m \<rho>)
  show ?case
  proof
    show "sbnd_env (ssubst_env \<theta> (SE m \<rho>)) \<subseteq> sbnd_env (SE m \<rho>)"
      by (rule sbnd_env_ssubst_subset)
  next
    show "sbnd_env (SE m \<rho>) \<subseteq> sbnd_env (ssubst_env \<theta> (SE m \<rho>))"
    proof
      fix i
      assume "i \<in> sbnd_env (SE m \<rho>)"
      then obtain x t where t: "fmlookup m x = Some t" and i: "i \<in> sbnd t"
        by (auto simp: fmlookup_ran'_iff)
      have tv: "valid_sty t"
        using SE.prems(2) t by auto
      have "sbnd (ssubst \<theta> t) = sbnd t"
        using SE.IH[OF fmran'I[OF t]] SE.prems(1) tv by blast
      moreover have "elookup (snd \<theta> \<rho>) x = None"
        using SE.prems t by (intro elookup_subst_none) (auto simp: fmdomI)
      ultimately have "ssubst \<theta> t \<in> fmran' (fmmap (ssubst \<theta>) m ++\<^sub>f fmmap smono (ebinds (snd \<theta> \<rho>)))"
        and "i \<in> sbnd (ssubst \<theta> t)"
        using t i unfolding fmran'_ssubst_binds by auto
      then show "i \<in> sbnd_env (ssubst_env \<theta> (SE m \<rho>))"
        by auto
    qed
  qed
qed auto

lemma sftv_ssubst: "sftv (ssubst \<theta> \<sigma>) \<subseteq> (\<Union>v \<in> sftv \<sigma>. ftv (vimg \<theta> v))"
  and sftv_env_ssubst: "sftv_env (ssubst_env \<theta> e) \<subseteq> (\<Union>v \<in> sftv_env e. ftv (vimg \<theta> v))"
proof (induction \<sigma> and e)
  case (SVar \<alpha>)
  then show ?case by simp
next
  case (SE m \<rho>)
  have \<rho>: "ftv (TEnv (snd \<theta> \<rho>)) \<subseteq> (\<Union>v \<in> sftv_env (SE m \<rho>). ftv (vimg \<theta> v))"
    by (auto intro!: bexI[of _ "Inr \<rho>"])
  show ?case
  proof
    fix v
    assume "v \<in> sftv_env (ssubst_env \<theta> (SE m \<rho>))"
    then consider "v = Inr (erow (snd \<theta> \<rho>))"
      | s where "s \<in> fmran' (fmmap (ssubst \<theta>) m ++\<^sub>f fmmap smono (ebinds (snd \<theta> \<rho>)))" "v \<in> sftv s"
      by auto
    then show "v \<in> (\<Union>v \<in> sftv_env (SE m \<rho>). ftv (vimg \<theta> v))"
    proof cases
      case 1
      then have "v \<in> ftv (TEnv (snd \<theta> \<rho>))"
        by (cases "snd \<theta> \<rho>") simp
      with \<rho> show ?thesis by blast
    next
      case (2 s)
      from 2(1) consider x A where "elookup (snd \<theta> \<rho>) x = Some A" "s = smono A"
        | x t where "fmlookup m x = Some t" "s = ssubst \<theta> t"
        unfolding fmran'_ssubst_binds by blast
      then show ?thesis
      proof cases
        case (1 x A)
        then have "A \<in> fmran' (ebinds (snd \<theta> \<rho>))"
          by (auto intro: fmran'I)
        then have "ftv A \<subseteq> ftv_env (Env (ebinds (snd \<theta> \<rho>)) (erow (snd \<theta> \<rho>)))"
          by (rule ftv_sub_ftv_env)
        with 1 2(2) have "v \<in> ftv (TEnv (snd \<theta> \<rho>))"
          by auto
        with \<rho> show ?thesis by blast
      next
        case (2 x t)
        have t: "t \<in> fmran' m"
          using 2(1) by (rule fmran'I)
        with 2 \<open>v \<in> sftv s\<close> SE.IH[OF t] obtain w where "w \<in> sftv t" and "v \<in> ftv (vimg \<theta> w)"
          by blast
        moreover from t \<open>w \<in> sftv t\<close> have "w \<in> sftv_env (SE m \<rho>)"
          by auto
        ultimately show ?thesis by blast
      qed
    qed
  qed
qed auto

text \<open>Definition 11 for the quantifier: \<open>(\<forall>\<alpha>\<^sub>1\<dots>\<forall>\<alpha>\<^sub>n.A)\<theta> = \<forall>\<alpha>\<^sub>1\<dots>\<forall>\<alpha>\<^sub>n.(A\<theta>)\<close> when the \<open>\<alpha>\<^sub>i\<close> are not in
  \<open>var(\<theta>)\<close> (note G12; otherwise the bound variables are renamed first).\<close>

lemma sclose_map_smono_idle:
  "(\<And>\<beta>. Inl \<beta> \<in> ftv A \<Longrightarrow> g \<beta> = None) \<Longrightarrow> sclose_map g (smono A) = smono A"
  by (rule sclose_map_idle) (simp add: Ftv_smono)

lemma ftv_elookup_subset:
  assumes "elookup E x = Some A"
  shows "ftv A \<subseteq> ftv_env E"
proof (cases E)
  case (Env m \<rho>)
  with assms have "A \<in> fmran' m"
    by (auto intro: fmran'I)
  then have "ftv A \<subseteq> ftv_env (Env m \<rho>)"
    by (rule ftv_sub_ftv_env)
  with Env show ?thesis by simp
qed

lemma ssubst_sclose_map:
  assumes "\<And>\<beta>. g \<beta> \<noteq> None \<Longrightarrow> Inl \<beta> \<notin> svar \<theta>"
  shows "ssubst \<theta> (sclose_map g \<sigma>) = sclose_map g (ssubst \<theta> \<sigma>)"
    and "ssubst_env \<theta> (sclose_map_env g e) = sclose_map_env g (ssubst_env \<theta> e)"
proof (induction \<sigma> and e)
  case (SVar \<beta>)
  show ?case
  proof (cases "g \<beta>")
    case None
    have "g \<gamma> = None" if "Inl \<gamma> \<in> ftv (fst \<theta> \<beta>)" for \<gamma>
    proof (cases "Inl \<beta> \<in> sdom \<theta>")
      case True
      then have "ftv (fst \<theta> \<beta>) \<subseteq> svar \<theta>"
        using ftv_vimg_subset_svar[of "Inl \<beta>" \<theta>] by simp
      then show ?thesis using assms that by blast
    next
      case False
      then show ?thesis using None that by (auto simp: in_sdom_iff)
    qed
    then have "sclose_map g (smono (fst \<theta> \<beta>)) = smono (fst \<theta> \<beta>)"
      by (rule sclose_map_smono_idle)
    then show ?thesis using None by simp
  next
    case (Some i)
    then have "Inl \<beta> \<notin> sdom \<theta>"
      using assms sdom_subset_svar by blast
    then show ?thesis using Some by (simp add: in_sdom_iff)
  qed
next
  case (SE m \<rho>)
  have binds: "sclose_map g (smono A) = smono A" if "elookup (snd \<theta> \<rho>) x = Some A" for x A
  proof (rule sclose_map_smono_idle)
    fix \<beta>
    assume \<beta>: "Inl \<beta> \<in> ftv A"
    have \<rho>: "Inr \<rho> \<in> sdom \<theta>"
      using that by (auto simp: in_sdom_iff)
    have "ftv A \<subseteq> ftv (vimg \<theta> (Inr \<rho>))"
      using ftv_elookup_subset[OF that] by simp
    also have "\<dots> \<subseteq> svar \<theta>"
      using \<rho> by (rule ftv_vimg_subset_svar)
    finally show "g \<beta> = None"
      using assms \<beta> by blast
  qed
  have "fmmap (sclose_map g) (fmmap (ssubst \<theta>) m ++\<^sub>f fmmap smono (ebinds (snd \<theta> \<rho>))) =
      fmmap (\<lambda>s. ssubst \<theta> (sclose_map g s)) m ++\<^sub>f fmmap smono (ebinds (snd \<theta> \<rho>))"
  proof (rule fmap_ext)
    fix x
    show "fmlookup (fmmap (sclose_map g) (fmmap (ssubst \<theta>) m ++\<^sub>f fmmap smono (ebinds (snd \<theta> \<rho>)))) x =
      fmlookup (fmmap (\<lambda>s. ssubst \<theta> (sclose_map g s)) m ++\<^sub>f fmmap smono (ebinds (snd \<theta> \<rho>))) x"
    proof (cases "elookup (snd \<theta> \<rho>) x")
      case None
      then have nd: "x |\<notin>| edom (snd \<theta> \<rho>)" by (simp add: elookup_None_iff)
      show ?thesis
      proof (cases "fmlookup m x")
        case (Some s)
        then have "s \<in> fmran' m" by (rule fmran'I)
        then have "ssubst \<theta> (sclose_map g s) = sclose_map g (ssubst \<theta> s)"
          by (rule SE.IH)
        with Some nd show ?thesis by simp
      qed (use nd in simp)
    next
      case (Some A)
      then have "x |\<in>| edom (snd \<theta> \<rho>)" using Some elookup_None_iff[of "snd \<theta> \<rho>" x] by auto
      with Some binds[OF Some] show ?thesis by simp
    qed
  qed
  then show ?case by (simp add: fmap.map_comp o_def)
qed simp_all

lemma ssubst_sforall:
  assumes "\<And>\<alpha>. \<alpha> \<in> set \<alpha>s \<Longrightarrow> Inl \<alpha> \<notin> svar \<theta>"
  shows "ssubst \<theta> (sforall \<alpha>s A) = sforall \<alpha>s (tsubst \<theta> A)"
proof -
  have "Inl \<beta> \<notin> svar \<theta>" if "list_index \<alpha>s \<beta> \<noteq> None" for \<beta>
  proof -
    from that have "\<beta> \<in> set \<alpha>s"
      by (auto simp: list_index_def)
    then show ?thesis by (rule assms)
  qed
  then have "ssubst \<theta> (sclose_map (list_index \<alpha>s) (smono A)) =
      sclose_map (list_index \<alpha>s) (ssubst \<theta> (smono A))"
    by (rule ssubst_sclose_map(1))
  then show ?thesis
    by (simp add: sforall_def)
qed

subsubsection \<open>Environment polytypes\<close>

lemma epdom_epsubst: "epdom (epsubst \<theta> \<Gamma>) = epdom \<Gamma> |\<union>| edom (snd \<theta> (eprow \<Gamma>))"
  by (cases \<Gamma>) simp

lemma eprow_epsubst [simp]: "eprow (epsubst \<theta> \<Gamma>) = erow (snd \<theta> (eprow \<Gamma>))"
  by (cases \<Gamma>) simp

lemma eplookup_epsubst:
  "eplookup (epsubst \<theta> \<Gamma>) x =
    (case elookup (snd \<theta> (eprow \<Gamma>)) x of Some A \<Rightarrow> Some (smono A)
     | None \<Rightarrow> map_option (ssubst \<theta>) (eplookup \<Gamma> x))"
  by (cases \<Gamma>) (simp only: epsubst.simps eplookup.simps eprow.simps fmlookup_ssubst_binds)

lemma epsubst_ext:
  "x |\<notin>| edom (snd \<theta> (eprow \<Gamma>)) \<Longrightarrow> epsubst \<theta> (\<lblot>x : \<sigma>\<rblot> \<Gamma>) = \<lblot>x : ssubst \<theta> \<sigma>\<rblot> (epsubst \<theta> \<Gamma>)"
  by (cases \<Gamma>) (simp add: fmmap_fmupd fmupd_fmadd_notin)

primrec ep_drop :: "var \<Rightarrow> envpoly \<Rightarrow> envpoly" where
  "ep_drop x (EP m \<rho>) = EP (fmdrop x m) \<rho>"

lemma epdom_ep_drop [simp]: "epdom (ep_drop x \<Gamma>) = epdom \<Gamma> |-| {|x|}"
  by (cases \<Gamma>) simp

lemma eprow_ep_drop [simp]: "eprow (ep_drop x \<Gamma>) = eprow \<Gamma>"
  by (cases \<Gamma>) simp

lemma eplookup_ep_drop [simp]: "eplookup (ep_drop x \<Gamma>) y = (if x = y then None else eplookup \<Gamma> y)"
  by (cases \<Gamma>) simp

lemma ep_ext_drop: "eplookup \<Gamma> x = Some \<sigma> \<Longrightarrow> \<lblot>x : \<sigma>\<rblot> (ep_drop x \<Gamma>) = \<Gamma>"
  by (rule ep_eqI) auto

lemma ep_drop_ext [simp]: "ep_drop x (\<lblot>x : \<sigma>\<rblot> \<Gamma>) = ep_drop x \<Gamma>"
  by (cases \<Gamma>) (simp add: fmdrop_fmupd_same)

lemma ep_drop_idle: "x |\<notin>| epdom \<Gamma> \<Longrightarrow> ep_drop x \<Gamma> = \<Gamma>"
  by (cases \<Gamma>) (simp add: fmdrop_idle)

lemma valid_ep_drop: "valid_ep \<Gamma> \<Longrightarrow> valid_ep (ep_drop x \<Gamma>)"
  by (cases \<Gamma>) auto

lemma Ftv_ep_lookup: "eplookup \<Gamma> x = Some \<sigma> \<Longrightarrow> Ftv \<sigma> \<subseteq> Ftv_ep \<Gamma>"
  by (cases \<Gamma>) (auto intro: fmran'I)

lemma Ftv_ep_drop: "Ftv_ep (ep_drop x \<Gamma>) \<subseteq> Ftv_ep \<Gamma>"
proof (cases \<Gamma>)
  case (EP m \<rho>)
  have "fmran' (fmdrop x m) \<subseteq> fmran' m"
    by (auto simp: fmlookup_ran'_iff split: if_splits)
  then show ?thesis using EP by auto
qed

lemma valid_ep_lookup: "valid_ep \<Gamma> \<Longrightarrow> eplookup \<Gamma> x = Some \<sigma> \<Longrightarrow> valid_sty \<sigma>"
  by (cases \<Gamma>) auto

subsubsection \<open>Renaming bound indices\<close>

text \<open>\<open>srename g \<sigma>\<close> renames each index \<open>i\<close> of \<open>\<sigma>\<close> to \<open>g i\<close>.  For \<open>g\<close> injective on the indices
  of \<open>\<sigma>\<close>, the renamed scheme has the same instances (\<open>sinsts_srename\<close>); \<open>sinsts \<sigma>\<close> is the set
  of the (well-formed) instances of \<open>\<sigma>\<close>, which Definition 18 uses.\<close>

primrec srename :: "(nat \<Rightarrow> nat) \<Rightarrow> sty \<Rightarrow> sty" and srename_env :: "(nat \<Rightarrow> nat) \<Rightarrow> senv \<Rightarrow> senv" where
  "srename g (SVar \<alpha>) = SVar \<alpha>"
| "srename g (SBnd i) = SBnd (g i)"
| "srename g (SEnv e) = SEnv (srename_env g e)"
| "srename g (SFun s t) = SFun (srename g s) (srename g t)"
| "srename_env g (SE m \<rho>) = SE (fmmap (srename g) m) \<rho>"

definition sinsts :: "sty \<Rightarrow> ty set" where
  "sinsts \<sigma> = {sinst f \<sigma> |f. \<forall>i. valid_ty (f i)}"

lemma sinst_srename: "sinst f (srename g \<sigma>) = sinst (f \<circ> g) \<sigma>"
  and sinst_env_srename: "sinst_env f (srename_env g e) = sinst_env (f \<circ> g) e"
proof (induction \<sigma> and e)
  case (SE m \<rho>)
  have "fmmap (\<lambda>s. sinst f (srename g s)) m = fmmap (sinst (f \<circ> g)) m"
  proof (rule fmap.map_cong0)
    fix s
    assume "s \<in> fmran' m"
    then show "sinst f (srename g s) = sinst (f \<circ> g) s"
      by (rule SE.IH)
  qed
  then show ?case by (simp only: srename_env.simps sinst_env.simps fmap.map_comp o_def)
qed simp_all

lemma srename_smono [simp]: "srename g (smono A) = smono A"
  and srename_env_smono [simp]: "srename_env g (smono_env E) = smono_env E"
proof (induction A and E)
  case (Env m \<rho>)
  have "fmmap (\<lambda>A. srename g (smono A)) m = fmmap smono m"
  proof (rule fmap.map_cong0)
    fix A
    assume "A \<in> fmran' m"
    then show "srename g (smono A) = smono A"
      by (rule Env.IH)
  qed
  then show ?case by (simp add: fmap.map_comp o_def)
qed simp_all

lemma sbnd_srename [simp]: "sbnd (srename g \<sigma>) = g ` sbnd \<sigma>"
  and sbnd_env_srename [simp]: "sbnd_env (srename_env g e) = g ` sbnd_env e"
  by (induction \<sigma> and e) (auto cong: SUP_cong_simp)

lemma Ftv_srename [simp]: "Ftv (srename g \<sigma>) = Ftv \<sigma>"
  and Ftv_env_srename [simp]: "Ftv_env (srename_env g e) = Ftv_env e"
  by (induction \<sigma> and e) (auto cong: SUP_cong_simp)

lemma Etv_srename [simp]: "Etv (srename g \<sigma>) = Etv \<sigma>"
  and Etv_env_srename [simp]: "Etv_env (srename_env g e) = Etv_env e"
  by (induction \<sigma> and e) (auto cong: SUP_cong_simp)

lemma sftv_srename [simp]: "sftv (srename g \<sigma>) = sftv \<sigma>"
  by (simp add: sftv_def)

lemma valid_srename [simp]: "valid_sty (srename g \<sigma>) \<longleftrightarrow> valid_sty \<sigma>"
  and valid_srename_env [simp]: "valid_senv (srename_env g e) \<longleftrightarrow> valid_senv e"
proof (induction \<sigma> and e)
  case (SE m \<rho>)
  have IH: "valid_sty (srename g s) \<longleftrightarrow> valid_sty s" if "fmlookup m x = Some s" for x s
    using SE.IH[OF fmran'I[OF that]] .
  then have "(\<forall>x s. fmlookup m x = Some s \<longrightarrow> valid_sty (srename g s)) \<longleftrightarrow>
      (\<forall>x s. fmlookup m x = Some s \<longrightarrow> valid_sty s)"
    by blast
  then show ?case
    by simp
qed simp_all

lemma ssubst_srename: "ssubst \<theta> (srename g \<sigma>) = srename g (ssubst \<theta> \<sigma>)"
  and ssubst_env_srename: "ssubst_env \<theta> (srename_env g e) = srename_env g (ssubst_env \<theta> e)"
proof (induction \<sigma> and e)
  case (SE m \<rho>)
  have "fmmap (\<lambda>s. ssubst \<theta> (srename g s)) m = fmmap (\<lambda>s. srename g (ssubst \<theta> s)) m"
  proof (rule fmap.map_cong0)
    fix s
    assume "s \<in> fmran' m"
    then show "ssubst \<theta> (srename g s) = srename g (ssubst \<theta> s)"
      by (rule SE.IH)
  qed
  then show ?case by (simp add: fmap.map_comp o_def)
qed simp_all

lemma srename_cong: "(\<And>i. i \<in> sbnd \<sigma> \<Longrightarrow> g i = h i) \<Longrightarrow> srename g \<sigma> = srename h \<sigma>"
  and srename_env_cong: "(\<And>i. i \<in> sbnd_env e \<Longrightarrow> g i = h i) \<Longrightarrow> srename_env g e = srename_env h e"
proof (induction \<sigma> and e)
  case (SE m \<rho>)
  have "fmmap (srename g) m = fmmap (srename h) m"
  proof (rule fmap.map_cong0)
    fix s
    assume s: "s \<in> fmran' m"
    show "srename g s = srename h s"
      by (rule SE.IH[OF s]) (use s SE.prems in auto)
  qed
  then show ?case by simp
qed auto

lemma srename_id [simp]: "srename (\<lambda>i. i) \<sigma> = \<sigma>"
  and srename_env_id [simp]: "srename_env (\<lambda>i. i) e = e"
proof (induction \<sigma> and e)
  case (SE m \<rho>)
  have "fmmap (srename (\<lambda>i. i)) m = m"
    by (rule fmap.map_ident_strong) (rule SE.IH)
  then show ?case by simp
qed simp_all

lemma srename_srename: "srename g (srename h \<sigma>) = srename (g \<circ> h) \<sigma>"
  and srename_env_srename: "srename_env g (srename_env h e) = srename_env (g \<circ> h) e"
proof (induction \<sigma> and e)
  case (SE m \<rho>)
  have "fmmap (\<lambda>s. srename g (srename h s)) m = fmmap (srename (g \<circ> h)) m"
  proof (rule fmap.map_cong0)
    fix s
    assume "s \<in> fmran' m"
    then show "srename g (srename h s) = srename (g \<circ> h) s"
      by (rule SE.IH)
  qed
  then show ?case by (simp only: srename_env.simps fmap.map_comp o_def)
qed simp_all

lemma srename_inv:
  "inj_on g (sbnd \<sigma>) \<Longrightarrow> srename (inv_into (sbnd \<sigma>) g) (srename g \<sigma>) = \<sigma>"
proof -
  assume inj: "inj_on g (sbnd \<sigma>)"
  have "srename (inv_into (sbnd \<sigma>) g) (srename g \<sigma>) = srename (inv_into (sbnd \<sigma>) g \<circ> g) \<sigma>"
    by (rule srename_srename)
  also have "\<dots> = srename (\<lambda>i. i) \<sigma>"
    by (rule srename_cong) (simp add: inj)
  finally show ?thesis by simp
qed

lemma sinsts_srename:
  assumes "inj_on g (sbnd \<sigma>)"
  shows "sinsts (srename g \<sigma>) = sinsts \<sigma>"
proof
  show "sinsts (srename g \<sigma>) \<subseteq> sinsts \<sigma>"
    by (auto simp: sinsts_def sinst_srename)
next
  show "sinsts \<sigma> \<subseteq> sinsts (srename g \<sigma>)"
  proof
    fix A
    assume "A \<in> sinsts \<sigma>"
    then obtain f where f: "\<forall>i. valid_ty (f i)" and A: "A = sinst f \<sigma>"
      by (auto simp: sinsts_def)
    let ?f = "f \<circ> inv_into (sbnd \<sigma>) g"
    have "sinst ?f (srename g \<sigma>) = sinst (?f \<circ> g) \<sigma>"
      by (rule sinst_srename)
    also have "\<dots> = sinst f \<sigma>"
      by (rule sinst_cong) (simp add: assms)
    finally have eq: "sinst ?f (srename g \<sigma>) = A"
      using A by simp
    have "\<forall>i. valid_ty (?f i)"
      using f by simp
    with eq show "A \<in> sinsts (srename g \<sigma>)"
      unfolding sinsts_def by blast
  qed
qed

lemma sinsts_smono [simp]: "sinsts (smono A) = {A}"
  unfolding sinsts_def by (auto intro: exI[of _ "\<lambda>_. TVar 0"])

lemma sinsts_nonempty: "sinsts \<sigma> \<noteq> {}"
  unfolding sinsts_def by (auto intro: exI[of _ "\<lambda>_. TVar 0"])

lemma valid_sinsts: "valid_sty \<sigma> \<Longrightarrow> A \<in> sinsts \<sigma> \<Longrightarrow> valid_ty A"
  unfolding sinsts_def by (auto intro: valid_sinst)

subsubsection \<open>United polytypes\<close>

primrec valid_u :: "upoly \<Rightarrow> bool" where
  "valid_u (UGen \<sigma>) = valid_sty \<sigma>"
| "valid_u (UEnv \<Gamma>) = valid_ep \<Gamma>"

lemma valid_u_ucanon [simp]: "valid_u (ucanon \<A>) \<longleftrightarrow> valid_u \<A>"
  by (induction \<A> rule: ucanon.induct) auto

lemma ucanon_usubst_ucanon: "ucanon (usubst \<theta> (ucanon \<A>)) = ucanon (usubst \<theta> \<A>)"
proof (induction \<A> rule: ucanon.induct)
  case (1 m \<rho>)
  show ?case
  proof (cases "sbnd_env (SE m \<rho>) = {}")
    case True
    then have "sbnd_env (ssubst_env \<theta> (SE m \<rho>)) = {}"
      using sbnd_env_ssubst_subset[of \<theta> "SE m \<rho>"] by blast
    with True show ?thesis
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
  ssubst.simps ssubst_env.simps epsubst.simps usubst.simps ssubst_sclose_map ssubst_sforall

end
