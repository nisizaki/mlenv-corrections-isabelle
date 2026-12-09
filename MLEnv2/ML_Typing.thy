theory ML_Typing
  imports Polytypes
begin

section \<open>The ML-polymorphic type system of \<open>ML\<^sub>e\<^sub>n\<^sub>v\<close> with quantified environment type variables (Sections 3.3 and 3.4, part 2)\<close>

text \<open>
  Definition 16, the examples of Section 3.3 and the let-expression of Section 3.4, following
  \<^verbatim>\<open>md/3-3-revised2.md\<close> (notes H5 and H6, and notes G14--G17 of part 1) and
  \<^verbatim>\<open>md/3-4-revised.md\<close> (notes G18 and G19), which part 2 does not change.

  As in part 1, a judgement \<open>\<Gamma> \<turnstile> M : \<E>\<close> has an environment polytype \<open>\<Gamma>\<close> and a united
  polytype \<open>\<E>\<close> (note G14).  A general polytype \<open>\<sigma>\<close> enters a judgement as \<open>ug \<sigma>\<close>, the united
  polytype in which an environment monotype is identified with the corresponding environment
  polytype (note G11), and every derivable judgement has a type in the normal form of
  \<open>ucanon\<close> (\<open>mltyping_ucanon\<close>).

  Rules TypeGen, TypeInst, EnvGen and EnvInst are read with a variable \<open>\<nu>\<close> of either kind
  (note H5).
  \<^item> Rule TypeGen closes a free variable \<open>v\<close> (\<open>Inl \<alpha>\<close> or \<open>Inr \<rho>\<close>) that is not free in the
    context.  The bound variable \<open>w\<close> that it becomes has the kind of \<open>v\<close>, is not a bound
    variable of \<open>\<sigma>\<close> (it may have the name of a free variable, even of \<open>v\<close>), and, for an
    environment type variable, has the prohibited variables of \<open>v\<close> (\<open>gen_name_ok v w\<close>).  \<open>sclose1 v w \<sigma>\<close> is \<open>\<forall>\<nu>.\<sigma>\<close>.  Any such name may be used, so schemes
    that differ only in the names of their bound variables are typed alike
    (\<open>mltyping_srename\<close>).
  \<^item> Rule TypeInst instantiates one bound variable \<open>w\<close> by an instantiation \<open>\<phi>\<close>:
    \<open>spinst \<phi> {w} \<sigma>\<close> is \<open>\<sigma>[\<nu> := A]\<close>.  For a bound environment type variable \<open>\<rho>\<close>, the condition
    \<open>valid_inst \<phi>\<close> makes \<open>[\<rho> := snd \<phi> \<rho>]\<close> a type substitution, as note H5 requires, and
    every such substitution \<open>[\<rho> := E]\<close> is given by the instantiation \<open>esingle \<rho> E\<close>
    (\<open>valid_inst_esingle\<close>).
  \<^item> Rules EnvGen and EnvInst do the same in one binding of an environment polytype.
  The four rules added by note H5 deal with quantified tails.  A quantified tail \<open>\<forall>\<rho>\<close> with
  \<open>PVar(\<rho>) = X\<close> is \<open>PAll X\<close> (theory \<open>Polytypes\<close>).
  \<^item> Rule TailGen quantifies the free tail \<open>\<rho>\<close> of the type of a term, if \<open>\<rho>\<close> is free neither in
    the context nor in the bindings of the type.
  \<^item> Rule TailInst instantiates a quantified tail by an environment monotype \<open>E\<close> such that
    \<open>[\<rho> := E]\<close> is a type substitution; the bindings of \<open>E\<close> are added.
  \<^item> Rule VarT gives \<open>\<forall>\<alpha>.\<alpha>\<close> (\<open>SBnd 0\<close>) to a variable that a context with a quantified tail
    neither binds nor prohibits.
  \<^item> Rule LamT types \<open>\<lambda>x.M\<close> in a context with a quantified tail that neither binds nor prohibits
    \<open>x\<close>, by taking the binding of \<open>x\<close> out of the tail.
  Of the two forms that note H5 leaves to the formalization, rules VarT and LamT are taken.

  As note G16 requires, the rules state the well-formedness of the environment polytypes and
  types that they introduce: the contexts of rules Var, VarT and Id, the polytype \<open>\<sigma>\<close> of rule
  Lam, the instantiations of rules TypeInst and EnvInst, and the environment monotype of rule
  TailInst.  The other environment polytypes and types are well formed because those of the
  premises are (\<open>mltyping_valid_ctx\<close>, \<open>mltyping_valid\<close>).

  The simple typing of the base session (theory \<open>Typing\<close>) is contained in this system
  (\<open>typing_imp_mltyping\<close>), as in part 1.  The notation \<open>\<turnstile>\<close> of the simple typing is removed
  here.
\<close>

no_notation typing ("_ \<turnstile> _ : _" [51, 51, 51] 50)

subsection \<open>General polytypes as united polytypes\<close>

definition ug :: "sty \<Rightarrow> upoly" where
  "ug \<sigma> = ucanon (UGen \<sigma>)"

lemma ug_smono_env [simp]: "ug (SEnv (smono_env E)) = UEnv (ep_mono E)"
  by (simp add: ug_def)

lemma ug_inject [simp]: "ug \<sigma> = ug \<tau> \<longleftrightarrow> \<sigma> = \<tau>"
  by (auto simp: ug_def ucanon_eq_iff doubleton_eq_iff)

lemma ug_eq_UEnv_iff: "ug \<sigma> = UEnv \<Gamma> \<longleftrightarrow> (\<exists>E. \<sigma> = smono (TEnv E) \<and> \<Gamma> = ep_mono E)"
proof
  assume eq: "ug \<sigma> = UEnv \<Gamma>"
  then have "ucanon (UGen \<sigma>) = ucanon (UEnv \<Gamma>)"
    by (simp add: ug_def)
  then have "UGen \<sigma> = UEnv \<Gamma> \<or> (\<exists>E. {UGen \<sigma>, UEnv \<Gamma>} = {UGen (smono (TEnv E)), UEnv (ep_mono E)})"
    by (simp only: ucanon_eq_iff)
  then show "\<exists>E. \<sigma> = smono (TEnv E) \<and> \<Gamma> = ep_mono E"
    by (auto simp: doubleton_eq_iff)
qed auto

lemma ug_UGen: "(\<And>E. \<sigma> \<noteq> smono (TEnv E)) \<Longrightarrow> ug \<sigma> = UGen \<sigma>"
proof -
  assume ne: "\<And>E. \<sigma> \<noteq> smono (TEnv E)"
  have "ucanon (UGen \<sigma>) = UGen \<sigma>"
  proof (cases "UGen \<sigma>" rule: ucanon.cases)
    case (1 m t)
    show ?thesis
    proof (cases "Btv_env (SE m t) = {}")
      case True
      then obtain E where E: "SE m t = smono_env E"
        using Btv_env_empty_iff by blast
      have "\<sigma> = smono (TEnv E)" using 1 E by simp
      with ne show ?thesis by blast
    next
      case False
      with 1 show ?thesis by (simp only: ucanon.simps if_False)
    qed
  qed auto
  then show ?thesis by (simp add: ug_def)
qed

lemma ucanon_ug [simp]: "ucanon (ug \<sigma>) = ug \<sigma>"
  by (simp add: ug_def)

lemma valid_u_ug [simp]: "valid_u (ug \<sigma>) \<longleftrightarrow> valid_sty \<sigma>"
  by (simp add: ug_def)

lemma Ftv_u_ug [simp]: "Ftv_u (ug \<sigma>) = Ftv \<sigma>"
  by (simp add: ug_def)

lemma fmran'_fmempty [simp]: "fmran' fmempty = {}"
  by (simp add: fmran'_alt_def)

lemma ep_mono_ext: "ep_mono (\<lbrace>x : A\<rbrace> E) = \<lblot>x : smono A\<rblot> (ep_mono E)"
  by (cases E) (simp add: fmmap_fmupd)

lemma epdom_ep_mono [simp]: "epdom (ep_mono E) = edom E"
  and eptl_ep_mono [simp]: "eptl (ep_mono E) = PFree (erow E)"
  by (cases E; simp)+

subsection \<open>Closing one variable\<close>

text \<open>\<open>sclose1 v w \<sigma>\<close> closes the free variable \<open>v\<close> of \<open>\<sigma>\<close> to the bound variable \<open>w\<close>: a general type
  variable \<open>Inl \<alpha>\<close> becomes the bound index \<open>i\<close> for \<open>w = Inl i\<close>, and an environment type
  variable \<open>Inr \<rho>\<close> becomes the bound tail \<open>\<rho>'\<close> for \<open>w = Inr \<rho>'\<close>.  The bound variable is an
  admissible name for \<open>v\<close> (\<open>gen_name_ok v w\<close>) if it has the kind of \<open>v\<close> and, for an environment
  type variable, the prohibited variables of \<open>v\<close>.\<close>

fun sclose1_tmap :: "tvar + evar \<Rightarrow> tvar + evar \<Rightarrow> tvar \<rightharpoonup> nat" where
  "sclose1_tmap (Inl \<alpha>) (Inl i) = [\<alpha> \<mapsto> i]"
| "sclose1_tmap v w = Map.empty"

fun sclose1_emap :: "tvar + evar \<Rightarrow> tvar + evar \<Rightarrow> evar \<rightharpoonup> evar" where
  "sclose1_emap (Inr \<rho>) (Inr \<rho>') = [\<rho> \<mapsto> \<rho>']"
| "sclose1_emap v w = Map.empty"

definition sclose1 :: "tvar + evar \<Rightarrow> tvar + evar \<Rightarrow> sty \<Rightarrow> sty" where
  "sclose1 v w = sclose_map (sclose1_tmap v w) (sclose1_emap v w)"

fun gen_name_ok :: "tvar + evar \<Rightarrow> tvar + evar \<Rightarrow> bool" where
  "gen_name_ok (Inl \<alpha>) (Inl i) = True"
| "gen_name_ok (Inr \<rho>) (Inr \<rho>') = (pvar \<rho>' = pvar \<rho>)"
| "gen_name_ok v w = False"

lemma sclose1_Inl [simp]: "sclose1 (Inl \<alpha>) (Inl i) = sclose_map [\<alpha> \<mapsto> i] Map.empty"
  and sclose1_Inr [simp]: "sclose1 (Inr \<rho>) (Inr \<rho>') = sclose_map Map.empty [\<rho> \<mapsto> \<rho>']"
  by (simp_all add: sclose1_def)

lemma gen_name_ok_iff:
  "gen_name_ok v w \<longleftrightarrow>
     (\<exists>\<alpha> i. v = Inl \<alpha> \<and> w = Inl i) \<or> (\<exists>\<rho> \<rho>'. v = Inr \<rho> \<and> w = Inr \<rho>' \<and> pvar \<rho>' = pvar \<rho>)"
  by (cases v; cases w) auto

lemma pvar_keep_sclose1: "gen_name_ok v w \<Longrightarrow> pvar_keep (sclose1_emap v w)"
  by (cases v; cases w) (auto simp: pvar_keep_def)

lemma valid_sclose1 [simp]: "gen_name_ok v w \<Longrightarrow> valid_sty (sclose1 v w \<sigma>) \<longleftrightarrow> valid_sty \<sigma>"
  unfolding sclose1_def using pvar_keep_sclose1 by (rule valid_sclose_map)

lemma Ftv_sclose1 [simp]: "gen_name_ok v w \<Longrightarrow> Ftv (sclose1 v w \<sigma>) = Ftv \<sigma> - {v}"
  by (cases v; cases w) auto

subsection \<open>Definition 16: the typing rules\<close>

inductive mltyping :: "envpoly \<Rightarrow> trm \<Rightarrow> upoly \<Rightarrow> bool"  ("_ \<turnstile> _ : _" [51, 51, 51] 50) where
  Var: "x |\<notin>| epdom \<Gamma> \<Longrightarrow> valid_ep (\<lblot>x : \<sigma>\<rblot> \<Gamma>) \<Longrightarrow> \<lblot>x : \<sigma>\<rblot> \<Gamma> \<turnstile> Var x : ug \<sigma>"
| Lam: "\<lblot>x : smono A\<rblot> \<Gamma> \<turnstile> M : ug (smono B) \<Longrightarrow> x |\<notin>| epdom \<Gamma> \<Longrightarrow> valid_sty \<sigma> \<Longrightarrow>
    \<lblot>x : \<sigma>\<rblot> \<Gamma> \<turnstile> Lam x M : ug (smono (A \<rightarrow> B))"
| App: "\<Gamma> \<turnstile> M : ug (smono (A \<rightarrow> B)) \<Longrightarrow> \<Gamma> \<turnstile> N : ug (smono A) \<Longrightarrow> \<Gamma> \<turnstile> App M N : ug (smono B)"
| Id: "valid_ep \<Gamma> \<Longrightarrow> \<Gamma> \<turnstile> Id : UEnv \<Gamma>"
| Extn: "\<Gamma> \<turnstile> M : ug \<sigma> \<Longrightarrow> \<Gamma> \<turnstile> N : UEnv (\<lblot>x : \<tau>\<rblot> \<Gamma>') \<Longrightarrow> x |\<notin>| epdom \<Gamma>' \<Longrightarrow>
    \<Gamma> \<turnstile> Extn M x N : UEnv (\<lblot>x : \<sigma>\<rblot> \<Gamma>')"
| Comp: "\<Gamma> \<turnstile> N : UEnv \<Gamma>' \<Longrightarrow> \<Gamma>' \<turnstile> M : \<E> \<Longrightarrow> \<Gamma> \<turnstile> Comp M N : \<E>"
| TypeGen: "\<Gamma> \<turnstile> M : ug \<sigma> \<Longrightarrow> v \<notin> Ftv_ep \<Gamma> \<Longrightarrow> gen_name_ok v w \<Longrightarrow> w \<notin> Btv \<sigma> \<Longrightarrow>
    \<Gamma> \<turnstile> M : ug (sclose1 v w \<sigma>)"
| TypeInst: "\<Gamma> \<turnstile> M : ug \<sigma> \<Longrightarrow> valid_inst \<phi> \<Longrightarrow> \<Gamma> \<turnstile> M : ug (spinst \<phi> {w} \<sigma>)"
| EnvGen: "\<Gamma> \<turnstile> M : UEnv (\<lblot>x : \<sigma>\<rblot> \<Gamma>') \<Longrightarrow> x |\<notin>| epdom \<Gamma>' \<Longrightarrow>
    v \<notin> Ftv_ep \<Gamma> \<union> Ftv_ep \<Gamma>' \<Longrightarrow> gen_name_ok v w \<Longrightarrow> w \<notin> Btv \<sigma> \<Longrightarrow>
    \<Gamma> \<turnstile> M : UEnv (\<lblot>x : sclose1 v w \<sigma>\<rblot> \<Gamma>')"
| EnvInst: "\<Gamma> \<turnstile> M : UEnv (\<lblot>x : \<sigma>\<rblot> \<Gamma>') \<Longrightarrow> x |\<notin>| epdom \<Gamma>' \<Longrightarrow> valid_inst \<phi> \<Longrightarrow>
    \<Gamma> \<turnstile> M : UEnv (\<lblot>x : spinst \<phi> {w} \<sigma>\<rblot> \<Gamma>')"
| TailGen: "\<Gamma> \<turnstile> M : UEnv (EP m (PFree \<rho>)) \<Longrightarrow> Inr \<rho> \<notin> Ftv_ep \<Gamma> \<union> (\<Union>s \<in> fmran' m. Ftv s) \<Longrightarrow>
    \<Gamma> \<turnstile> M : UEnv (EP m (PAll (pvar \<rho>)))"
| TailInst: "\<Gamma> \<turnstile> M : UEnv (EP m (PAll X)) \<Longrightarrow> valid_env E \<Longrightarrow> edom E |\<inter>| X = {||} \<Longrightarrow>
    X |\<subseteq>| pvar (erow E) \<Longrightarrow> \<Gamma> \<turnstile> M : UEnv (EP (m ++\<^sub>f fmmap smono (ebinds E)) (PFree (erow E)))"
| VarT: "valid_ep (EP m (PAll X)) \<Longrightarrow> y |\<notin>| fmdom m \<Longrightarrow> y |\<notin>| X \<Longrightarrow>
    EP m (PAll X) \<turnstile> Var y : ug (SBnd 0)"
| LamT: "\<lblot>x : smono A\<rblot> (EP m (PAll (finsert x X))) \<turnstile> M : ug (smono B) \<Longrightarrow> x |\<notin>| fmdom m \<Longrightarrow>
    x |\<notin>| X \<Longrightarrow> EP m (PAll X) \<turnstile> Lam x M : ug (smono (A \<rightarrow> B))"

lemmas Definition_16 = mltyping.intros

subsection \<open>Well-formedness of judgements\<close>

text \<open>The context of a derivable judgement is well formed, and so is its type (note G16).  The
  type is in the normal form of \<open>ucanon\<close>.\<close>

lemma valid_ep_PAll_insert:
  assumes "valid_ep (\<lblot>x : \<sigma>\<rblot> (EP m (PAll (finsert x X))))" and "x |\<notin>| fmdom m"
  shows "valid_ep (EP m (PAll X))" and "valid_sty \<sigma>"
proof -
  have dom: "finsert x (fmdom m) |\<subseteq>| finsert x X" and vals: "\<And>y s. fmlookup (fmupd x \<sigma> m) y = Some s \<Longrightarrow> valid_sty s"
    using assms(1) by auto
  have "fmdom m |\<subseteq>| X"
    using dom assms(2) by auto
  moreover have "valid_sty s" if "fmlookup m y = Some s" for y s
  proof -
    have "y \<noteq> x" using that assms(2) by (auto dest: fmdomI)
    with that show ?thesis using vals[of y s] by simp
  qed
  ultimately show "valid_ep (EP m (PAll X))" by simp
  show "valid_sty \<sigma>" using vals[of x \<sigma>] by simp
qed

lemma mltyping_valid_ctx: "\<Gamma> \<turnstile> M : \<E> \<Longrightarrow> valid_ep \<Gamma>"
proof (induction rule: mltyping.induct)
  case (Lam x A \<Gamma> M B \<sigma>)
  then show ?case by (simp add: valid_ep_ext)
next
  case (LamT x A m X M B)
  show ?case using LamT.IH LamT.hyps(2) by (rule valid_ep_PAll_insert(1))
qed simp_all

lemma mltyping_valid: "\<Gamma> \<turnstile> M : \<E> \<Longrightarrow> valid_u \<E>"
proof (induction rule: mltyping.induct)
  case (Var x \<Gamma> \<sigma>)
  then show ?case by (simp add: valid_ep_ext)
next
  case (Lam x A \<Gamma> M B \<sigma>)
  then have "valid_ep (\<lblot>x : smono A\<rblot> \<Gamma>)" by (blast dest: mltyping_valid_ctx)
  with Lam show ?case by (simp add: valid_ep_ext)
next
  case (Extn \<Gamma> M \<sigma> N x \<tau> \<Gamma>')
  then show ?case by (simp add: valid_ep_ext)
next
  case (TypeGen \<Gamma> M \<sigma> v w)
  then show ?case by simp
next
  case (TypeInst \<Gamma> M \<sigma> \<phi> w)
  then show ?case by (simp add: valid_spinst)
next
  case (EnvGen \<Gamma> M x \<sigma> \<Gamma>' v w)
  then show ?case by (simp add: valid_ep_ext)
next
  case (EnvInst \<Gamma> M x \<sigma> \<Gamma>' \<phi> w)
  then show ?case by (simp add: valid_ep_ext valid_spinst)
next
  case (TailInst \<Gamma> M m X E)
  have "valid_ep (EP m (PAll X))"
    using TailInst.IH by simp
  then have dom: "fmdom m |\<subseteq>| X" and vm: "\<And>x s. fmlookup m x = Some s \<Longrightarrow> valid_sty s"
    by auto
  have "fmdom (m ++\<^sub>f fmmap smono (ebinds E)) |\<subseteq>| pvar (erow E)"
    using dom TailInst.hyps(4) valid_env_edom_pvar[OF TailInst.hyps(2)] by auto
  moreover have "valid_sty s" if "fmlookup (m ++\<^sub>f fmmap smono (ebinds E)) x = Some s" for x s
  proof (cases "x |\<in>| edom E")
    case True
    with that obtain A where "elookup E x = Some A" and "s = smono A" by auto
    with TailInst.hyps(2) show ?thesis by (simp add: valid_ty_elookup)
  next
    case False
    with that have "fmlookup m x = Some s" by simp
    then show ?thesis by (rule vm)
  qed
  ultimately show ?case by simp
next
  case (LamT x A m X M B)
  then have "valid_ep (\<lblot>x : smono A\<rblot> (EP m (PAll (finsert x X))))"
    by (blast dest: mltyping_valid_ctx)
  then have "valid_sty (smono A)"
    using LamT.hyps(2) by (rule valid_ep_PAll_insert(2))
  with LamT.IH show ?case by simp
qed simp_all

lemma mltyping_ucanon: "\<Gamma> \<turnstile> M : \<E> \<Longrightarrow> ucanon \<E> = \<E>"
  by (induction rule: mltyping.induct) simp_all

subsection \<open>Instantiating one variable\<close>

text \<open>Formalization only: the instantiations of a single variable used in the examples.  The
  substitutions \<open>tsingle\<close> and \<open>esingle\<close> of the base session instantiate the bound index \<open>i\<close> by
  \<open>A\<close> and the bound tail \<open>\<rho>\<close> by \<open>E\<close>.\<close>

lemma valid_inst_tsingle: "valid_ty A \<Longrightarrow> valid_inst (tsingle i A)"
  by (rule valid_subst_inst) (simp add: valid_tsingle_iff)

lemma valid_inst_esingle:
  "valid_env E \<Longrightarrow> edom E |\<inter>| pvar \<rho> = {||} \<Longrightarrow> pvar \<rho> |\<subseteq>| pvar (erow E) \<Longrightarrow> valid_inst (esingle \<rho> E)"
  by (rule valid_subst_inst) (simp add: valid_esingle_iff)

subsection \<open>The examples of Section 3.3\<close>

text \<open>An environment type variable \<open>\<rho>\<close> is the environment polytype \<open>EP fmempty (PFree \<rho>)\<close>
  without bindings.  The examples assume \<open>x, f \<in> PVar(\<rho>)\<close> (note G16) and \<open>f \<noteq> x\<close>, as in part 1.\<close>

abbreviation eprho :: "evar \<Rightarrow> envpoly" where
  "eprho \<rho> \<equiv> EP fmempty (PFree \<rho>)"

lemma example_3_3_Lam_Var:
  assumes "x |\<in>| pvar \<rho>"
  shows "\<lblot>x : SVar \<gamma>\<rblot> eprho \<rho> \<turnstile> Lam x (Var x) : ug (smono (TVar \<alpha> \<rightarrow> TVar \<alpha>))"
proof (rule mltyping.Lam)
  show "\<lblot>x : smono (TVar \<alpha>)\<rblot> eprho \<rho> \<turnstile> Var x : ug (smono (TVar \<alpha>))"
    by (rule mltyping.Var) (use assms in simp_all)
qed simp_all

lemma example_3_3_Lam_Lam_Var:
  assumes "x |\<in>| pvar \<rho>"
  shows "\<lblot>x : SVar \<gamma>\<rblot> eprho \<rho> \<turnstile> Lam x (Lam x (Var x)) : ug (smono (TVar \<beta> \<rightarrow> TVar \<alpha> \<rightarrow> TVar \<alpha>))"
proof (rule mltyping.Lam)
  show "\<lblot>x : smono (TVar \<beta>)\<rblot> eprho \<rho> \<turnstile> Lam x (Var x) : ug (smono (TVar \<alpha> \<rightarrow> TVar \<alpha>))"
    using example_3_3_Lam_Var[OF assms, of \<beta> \<alpha>] by simp
qed simp_all

text \<open>The polymorphic example: \<open>(\<lambda>f.id)(\<lambda>x.x)\<close> and \<open>(f f) \<circ> ((\<lambda>f.id)(\<lambda>x.x))\<close>.  The type of
  \<open>\<lambda>f.id\<close> is taken with \<open>\<beta> := \<alpha> \<rightarrow> \<alpha>\<close> (note G17).  Rule EnvGen needs \<open>\<alpha> \<noteq> \<gamma>\<^sub>1, \<gamma>\<^sub>2\<close>; the bound
  \<open>\<alpha>\<close> of \<open>\<forall>\<alpha>.\<alpha> \<rightarrow> \<alpha>\<close> is the index 0, and \<open>\<alpha>'\<close> is any type variable.\<close>

context
  fixes f x :: var and \<rho> :: evar and \<alpha> \<alpha>' \<gamma>\<^sub>1 \<gamma>\<^sub>2 :: tvar
  assumes fx: "f \<noteq> x" and pv: "f |\<in>| pvar \<rho>" "x |\<in>| pvar \<rho>"
    and \<alpha>\<gamma>: "\<alpha> \<noteq> \<gamma>\<^sub>1" "\<alpha> \<noteq> \<gamma>\<^sub>2"
begin

lemma example_3_3_lam_f_id:
  "\<lblot>f : SVar \<gamma>\<^sub>1\<rblot> \<lblot>x : SVar \<gamma>\<^sub>2\<rblot> eprho \<rho> \<turnstile> Lam f Id :
     ug (smono ((TVar \<alpha> \<rightarrow> TVar \<alpha>) \<rightarrow> TEnv (\<lbrace>f : TVar \<alpha> \<rightarrow> TVar \<alpha>\<rbrace> \<lbrace>x : TVar \<gamma>\<^sub>2\<rbrace> Env fmempty \<rho>)))"
proof (rule mltyping.Lam)
  let ?\<Gamma> = "\<lblot>f : smono (TVar \<alpha> \<rightarrow> TVar \<alpha>)\<rblot> \<lblot>x : SVar \<gamma>\<^sub>2\<rblot> eprho \<rho>"
  have "ep_mono (\<lbrace>f : TVar \<alpha> \<rightarrow> TVar \<alpha>\<rbrace> \<lbrace>x : TVar \<gamma>\<^sub>2\<rbrace> Env fmempty \<rho>) = ?\<Gamma>"
    by (simp add: fmmap_fmupd)
  moreover have "?\<Gamma> \<turnstile> Id : UEnv ?\<Gamma>"
    using fx pv by (intro mltyping.Id) (simp add: valid_ep_ext)
  ultimately show "?\<Gamma> \<turnstile> Id :
      ug (smono (TEnv (\<lbrace>f : TVar \<alpha> \<rightarrow> TVar \<alpha>\<rbrace> \<lbrace>x : TVar \<gamma>\<^sub>2\<rbrace> Env fmempty \<rho>)))"
    by (simp only: smono.simps ug_smono_env)
qed (use fx in simp_all)

lemma example_3_3_lam_x_x:
  "\<lblot>f : SVar \<gamma>\<^sub>1\<rblot> \<lblot>x : SVar \<gamma>\<^sub>2\<rblot> eprho \<rho> \<turnstile> Lam x (Var x) : ug (smono (TVar \<alpha> \<rightarrow> TVar \<alpha>))"
proof -
  have "\<lblot>x : SVar \<gamma>\<^sub>2\<rblot> \<lblot>f : SVar \<gamma>\<^sub>1\<rblot> eprho \<rho> \<turnstile> Lam x (Var x) : ug (smono (TVar \<alpha> \<rightarrow> TVar \<alpha>))"
  proof (rule mltyping.Lam)
    show "\<lblot>x : smono (TVar \<alpha>)\<rblot> \<lblot>f : SVar \<gamma>\<^sub>1\<rblot> eprho \<rho> \<turnstile> Var x : ug (smono (TVar \<alpha>))"
      by (rule mltyping.Var) (use fx pv in \<open>simp_all add: valid_ep_ext\<close>)
  qed (use fx in simp_all)
  then show ?thesis
    using fx by (simp add: fmupd_reorder_neq)
qed

text \<open>\<open>{f : \<gamma>\<^sub>1}{x : \<gamma>\<^sub>2}\<rho> \<turnstile> (\<lambda>f.id)(\<lambda>x.x) : {f : \<alpha> \<rightarrow> \<alpha>}{x : \<gamma>\<^sub>2}\<rho>\<close>.\<close>

lemma example_3_3_app:
  "\<lblot>f : SVar \<gamma>\<^sub>1\<rblot> \<lblot>x : SVar \<gamma>\<^sub>2\<rblot> eprho \<rho> \<turnstile> App (Lam f Id) (Lam x (Var x)) :
     UEnv (\<lblot>f : smono (TVar \<alpha> \<rightarrow> TVar \<alpha>)\<rblot> \<lblot>x : SVar \<gamma>\<^sub>2\<rblot> eprho \<rho>)"
proof -
  have "\<lblot>f : SVar \<gamma>\<^sub>1\<rblot> \<lblot>x : SVar \<gamma>\<^sub>2\<rblot> eprho \<rho> \<turnstile> App (Lam f Id) (Lam x (Var x)) :
      ug (smono (TEnv (\<lbrace>f : TVar \<alpha> \<rightarrow> TVar \<alpha>\<rbrace> \<lbrace>x : TVar \<gamma>\<^sub>2\<rbrace> Env fmempty \<rho>)))"
    by (rule mltyping.App[OF example_3_3_lam_f_id example_3_3_lam_x_x])
  moreover have "ug (smono (TEnv (\<lbrace>f : TVar \<alpha> \<rightarrow> TVar \<alpha>\<rbrace> \<lbrace>x : TVar \<gamma>\<^sub>2\<rbrace> Env fmempty \<rho>))) =
      UEnv (\<lblot>f : smono (TVar \<alpha> \<rightarrow> TVar \<alpha>)\<rblot> \<lblot>x : SVar \<gamma>\<^sub>2\<rblot> eprho \<rho>)"
    by (simp only: smono.simps ug_smono_env ep_mono_ext ep_mono_Env fmmap_empty)
  ultimately show ?thesis
    by (simp only:)
qed

text \<open>Rule EnvGen: \<open>{f : \<gamma>\<^sub>1}{x : \<gamma>\<^sub>2}\<rho> \<turnstile> (\<lambda>f.id)(\<lambda>x.x) : {f : \<forall>\<alpha>.\<alpha> \<rightarrow> \<alpha>}{x : \<gamma>\<^sub>2}\<rho>\<close>.\<close>

lemma example_3_3_envgen:
  "\<lblot>f : SVar \<gamma>\<^sub>1\<rblot> \<lblot>x : SVar \<gamma>\<^sub>2\<rblot> eprho \<rho> \<turnstile> App (Lam f Id) (Lam x (Var x)) :
     UEnv (\<lblot>f : SFun (SBnd 0) (SBnd 0)\<rblot> \<lblot>x : SVar \<gamma>\<^sub>2\<rblot> eprho \<rho>)"
proof -
  have "\<lblot>f : SVar \<gamma>\<^sub>1\<rblot> \<lblot>x : SVar \<gamma>\<^sub>2\<rblot> eprho \<rho> \<turnstile> App (Lam f Id) (Lam x (Var x)) :
      UEnv (\<lblot>f : sclose1 (Inl \<alpha>) (Inl 0) (smono (TVar \<alpha> \<rightarrow> TVar \<alpha>))\<rblot> \<lblot>x : SVar \<gamma>\<^sub>2\<rblot> eprho \<rho>)"
  proof (rule mltyping.EnvGen[OF example_3_3_app])
    show "Inl \<alpha> \<notin> Ftv_ep (\<lblot>f : SVar \<gamma>\<^sub>1\<rblot> \<lblot>x : SVar \<gamma>\<^sub>2\<rblot> eprho \<rho>) \<union> Ftv_ep (\<lblot>x : SVar \<gamma>\<^sub>2\<rblot> eprho \<rho>)"
      using \<alpha>\<gamma> fx by (auto simp: fmlookup_ran'_iff Ball_def split: if_splits)
  qed (use fx in simp_all)
  then show ?thesis
    by simp
qed

text \<open>The two occurrences of \<open>f\<close> in \<open>f f\<close>: rule Var and then rule TypeInst.\<close>

lemma example_3_3_f_inst:
  assumes "valid_ty A"
  shows "\<lblot>f : SFun (SBnd 0) (SBnd 0)\<rblot> \<lblot>x : SVar \<gamma>\<^sub>2\<rblot> eprho \<rho> \<turnstile> Var f : ug (smono (A \<rightarrow> A))"
proof -
  have "\<lblot>f : SFun (SBnd 0) (SBnd 0)\<rblot> \<lblot>x : SVar \<gamma>\<^sub>2\<rblot> eprho \<rho> \<turnstile> Var f : ug (SFun (SBnd 0) (SBnd 0))"
    by (rule mltyping.Var) (use fx pv in \<open>simp_all add: valid_ep_ext\<close>)
  then have "\<lblot>f : SFun (SBnd 0) (SBnd 0)\<rblot> \<lblot>x : SVar \<gamma>\<^sub>2\<rblot> eprho \<rho> \<turnstile> Var f :
      ug (spinst (tsingle 0 A) {Inl 0} (SFun (SBnd 0) (SBnd 0)))"
    by (rule mltyping.TypeInst) (rule valid_inst_tsingle[OF assms])
  then show ?thesis by (simp add: tsingle_def)
qed

lemma example_3_3_ff:
  "\<lblot>f : SFun (SBnd 0) (SBnd 0)\<rblot> \<lblot>x : SVar \<gamma>\<^sub>2\<rblot> eprho \<rho> \<turnstile> App (Var f) (Var f) :
     ug (smono (TVar \<alpha>' \<rightarrow> TVar \<alpha>'))"
proof (rule mltyping.App)
  show "\<lblot>f : SFun (SBnd 0) (SBnd 0)\<rblot> \<lblot>x : SVar \<gamma>\<^sub>2\<rblot> eprho \<rho> \<turnstile> Var f :
      ug (smono ((TVar \<alpha>' \<rightarrow> TVar \<alpha>') \<rightarrow> TVar \<alpha>' \<rightarrow> TVar \<alpha>'))"
    by (rule example_3_3_f_inst) simp
  show "\<lblot>f : SFun (SBnd 0) (SBnd 0)\<rblot> \<lblot>x : SVar \<gamma>\<^sub>2\<rblot> eprho \<rho> \<turnstile> Var f : ug (smono (TVar \<alpha>' \<rightarrow> TVar \<alpha>'))"
    by (rule example_3_3_f_inst) simp
qed

text \<open>\<open>{f : \<gamma>\<^sub>1}{x : \<gamma>\<^sub>2}\<rho> \<turnstile> (f f) \<circ> ((\<lambda>f.id)(\<lambda>x.x)) : \<alpha>' \<rightarrow> \<alpha>'\<close> by rule Comp (note G15).\<close>

theorem example_3_3:
  "\<lblot>f : SVar \<gamma>\<^sub>1\<rblot> \<lblot>x : SVar \<gamma>\<^sub>2\<rblot> eprho \<rho> \<turnstile>
     Comp (App (Var f) (Var f)) (App (Lam f Id) (Lam x (Var x))) : ug (smono (TVar \<alpha>' \<rightarrow> TVar \<alpha>'))"
  by (rule mltyping.Comp[OF example_3_3_envgen example_3_3_ff])

end

subsection \<open>Section 3.4: the let-expression\<close>

text \<open>As in part 1: \<open>let x = N in M \<equiv> M \<circ> ((N/x)\<cdot>id)\<close> is \<open>mlet x N M\<close>.  For a context that
  binds \<open>x\<close>, say \<open>{x : \<tau>\<^sub>0}\<Gamma>\<^sub>0\<close>, the typing rule of ML for let-expressions is derived: rule Extn
  replaces the binding of \<open>x\<close> (note G19), and rule Comp takes its premises in the corrected
  order (note G15).\<close>

definition mlet :: "var \<Rightarrow> trm \<Rightarrow> trm \<Rightarrow> trm" where
  "mlet x N M = Comp M (Extn N x Id)"

theorem let_typing:
  assumes "\<lblot>x : \<tau>\<^sub>0\<rblot> \<Gamma>\<^sub>0 \<turnstile> N : ug \<sigma>" and "\<lblot>x : \<sigma>\<rblot> \<Gamma>\<^sub>0 \<turnstile> M : \<E>" and "x |\<notin>| epdom \<Gamma>\<^sub>0"
  shows "\<lblot>x : \<tau>\<^sub>0\<rblot> \<Gamma>\<^sub>0 \<turnstile> mlet x N M : \<E>"
proof -
  have "valid_ep (\<lblot>x : \<tau>\<^sub>0\<rblot> \<Gamma>\<^sub>0)"
    using assms(1) by (rule mltyping_valid_ctx)
  then have "\<lblot>x : \<tau>\<^sub>0\<rblot> \<Gamma>\<^sub>0 \<turnstile> Id : UEnv (\<lblot>x : \<tau>\<^sub>0\<rblot> \<Gamma>\<^sub>0)"
    by (rule mltyping.Id)
  with assms(1,3) have "\<lblot>x : \<tau>\<^sub>0\<rblot> \<Gamma>\<^sub>0 \<turnstile> Extn N x Id : UEnv (\<lblot>x : \<sigma>\<rblot> \<Gamma>\<^sub>0)"
    by (intro mltyping.Extn)
  then show ?thesis
    unfolding mlet_def using assms(2) by (rule mltyping.Comp)
qed

lemmas Section_3_4_let = mlet_def let_typing

subsection \<open>Polymorphism over environments (note H6)\<close>

text \<open>The example added at the end of Section 3.3 (note H6).  \<open>L = \<lambda>e.(id \<circ> e)\<close> is the identity
  function on environments, and \<open>\<Gamma> = {z : \<gamma>}{e : \<delta>}\<rho>\<close> with \<open>z, e \<in> PVar(\<rho>)\<close> and \<open>z \<noteq> e\<close>.  For
  every environment monotype \<open>E\<close>, \<open>\<Gamma> \<turnstile> L : E \<rightarrow> E\<close>.  For a fresh \<open>\<rho>\<^sub>1\<close> with \<open>PVar(\<rho>\<^sub>1) = \<emptyset>\<close>,
  rules Extn and EnvGen give \<open>(L/z)\<cdot>id\<close> the type \<open>{z : \<forall>\<rho>\<^sub>1.\<rho>\<^sub>1 \<rightarrow> \<rho>\<^sub>1}{e : \<delta>}\<rho>\<close>, whose
  binding of \<open>z\<close> has every instance \<open>E \<rightarrow> E\<close> (rules Var and TypeInst).  The bound tail
  \<open>\<rho>\<^sub>1\<close> of \<open>\<forall>\<rho>\<^sub>1.\<rho>\<^sub>1 \<rightarrow> \<rho>\<^sub>1\<close> is named by \<open>\<rho>\<^sub>1\<close> itself.\<close>

definition env_id :: "var \<Rightarrow> trm" where
  "env_id e = Lam e (Comp Id (Var e))"

definition env_id_scheme :: "evar \<Rightarrow> sty" where
  "env_id_scheme \<rho>\<^sub>1 = SFun (SEnv (SE fmempty (TBnd \<rho>\<^sub>1))) (SEnv (SE fmempty (TBnd \<rho>\<^sub>1)))"

context
  fixes z e :: var and \<rho> \<rho>\<^sub>1 :: evar and \<gamma> \<delta> :: tvar
  assumes ze: "z \<noteq> e" and pv: "z |\<in>| pvar \<rho>" "e |\<in>| pvar \<rho>" and \<rho>\<^sub>1: "pvar \<rho>\<^sub>1 = {||}"
begin

lemma example_H6_env_id:
  assumes E: "valid_env E"
  shows "\<lblot>z : SVar \<gamma>\<rblot> \<lblot>e : SVar \<delta>\<rblot> eprho \<rho> \<turnstile> env_id e : ug (smono (TEnv E \<rightarrow> TEnv E))"
proof -
  let ?\<Gamma> = "\<lblot>e : smono (TEnv E)\<rblot> \<lblot>z : SVar \<gamma>\<rblot> eprho \<rho>"
  have ve: "valid_ep ?\<Gamma>"
    using ze pv E by (simp add: valid_ep_ext)
  have "?\<Gamma> \<turnstile> Var e : ug (smono (TEnv E))"
    by (rule mltyping.Var) (use ze ve in simp_all)
  then have v: "?\<Gamma> \<turnstile> Var e : UEnv (ep_mono E)"
    by (simp only: smono.simps ug_smono_env)
  have "ep_mono E \<turnstile> Id : UEnv (ep_mono E)"
    using E by (intro mltyping.Id) simp
  then have "ep_mono E \<turnstile> Id : ug (smono (TEnv E))"
    by (simp only: smono.simps ug_smono_env)
  with v have "?\<Gamma> \<turnstile> Comp Id (Var e) : ug (smono (TEnv E))"
    by (rule mltyping.Comp)
  then have "\<lblot>e : SVar \<delta>\<rblot> \<lblot>z : SVar \<gamma>\<rblot> eprho \<rho> \<turnstile> Lam e (Comp Id (Var e)) : ug (smono (TEnv E \<rightarrow> TEnv E))"
    by (rule mltyping.Lam) (use ze in simp_all)
  then show ?thesis
    using ze by (simp add: env_id_def fmupd_reorder_neq)
qed

lemma sclose1_env_id: "sclose1 (Inr \<rho>\<^sub>1) (Inr \<rho>\<^sub>1) (smono (TEnv (Env fmempty \<rho>\<^sub>1) \<rightarrow> TEnv (Env fmempty \<rho>\<^sub>1))) =
    env_id_scheme \<rho>\<^sub>1"
  by (simp add: env_id_scheme_def)

theorem example_H6:
  "\<lblot>z : SVar \<gamma>\<rblot> \<lblot>e : SVar \<delta>\<rblot> eprho \<rho> \<turnstile> Extn (env_id e) z Id :
     UEnv (\<lblot>z : env_id_scheme \<rho>\<^sub>1\<rblot> \<lblot>e : SVar \<delta>\<rblot> eprho \<rho>)"
proof -
  let ?\<Gamma> = "\<lblot>z : SVar \<gamma>\<rblot> \<lblot>e : SVar \<delta>\<rblot> eprho \<rho>" and ?\<Gamma>' = "\<lblot>e : SVar \<delta>\<rblot> eprho \<rho>"
  let ?A = "smono (TEnv (Env fmempty \<rho>\<^sub>1) \<rightarrow> TEnv (Env fmempty \<rho>\<^sub>1))"
  have z: "z |\<notin>| epdom ?\<Gamma>'"
    using ze by simp
  have "?\<Gamma> \<turnstile> env_id e : ug ?A"
    using \<rho>\<^sub>1 by (intro example_H6_env_id) simp
  moreover have "?\<Gamma> \<turnstile> Id : UEnv ?\<Gamma>"
    using ze pv by (intro mltyping.Id) (simp add: valid_ep_ext)
  ultimately have ext: "?\<Gamma> \<turnstile> Extn (env_id e) z Id : UEnv (\<lblot>z : ?A\<rblot> ?\<Gamma>')"
    using z by (rule mltyping.Extn)
  have fr: "Inr \<rho>\<^sub>1 \<notin> Ftv_ep ?\<Gamma> \<union> Ftv_ep ?\<Gamma>'"
    using \<rho>\<^sub>1 pv ze by (auto simp: fmlookup_ran'_iff split: if_splits)
  have "?\<Gamma> \<turnstile> Extn (env_id e) z Id :
      UEnv (\<lblot>z : sclose1 (Inr \<rho>\<^sub>1) (Inr \<rho>\<^sub>1) ?A\<rblot> ?\<Gamma>')"
    using ext z fr by (rule mltyping.EnvGen) simp_all
  then show ?thesis
    by (simp only: sclose1_env_id)
qed

text \<open>In \<open>let z = L in M\<close>, the body \<open>M\<close> may use \<open>z\<close> at every environment type.\<close>

lemma example_H6_inst:
  assumes E: "valid_env E"
  shows "\<lblot>z : env_id_scheme \<rho>\<^sub>1\<rblot> \<lblot>e : SVar \<delta>\<rblot> eprho \<rho> \<turnstile> Var z : ug (smono (TEnv E \<rightarrow> TEnv E))"
proof -
  have "\<lblot>z : env_id_scheme \<rho>\<^sub>1\<rblot> \<lblot>e : SVar \<delta>\<rblot> eprho \<rho> \<turnstile> Var z : ug (env_id_scheme \<rho>\<^sub>1)"
    using ze pv by (intro mltyping.Var) (simp_all add: valid_ep_ext env_id_scheme_def \<rho>\<^sub>1)
  then have "\<lblot>z : env_id_scheme \<rho>\<^sub>1\<rblot> \<lblot>e : SVar \<delta>\<rblot> eprho \<rho> \<turnstile> Var z :
      ug (spinst (esingle \<rho>\<^sub>1 E) {Inr \<rho>\<^sub>1} (env_id_scheme \<rho>\<^sub>1))"
    by (rule mltyping.TypeInst) (rule valid_inst_esingle; use E \<rho>\<^sub>1 in simp)
  moreover have "spinst (esingle \<rho>\<^sub>1 E) {Inr \<rho>\<^sub>1} (env_id_scheme \<rho>\<^sub>1) = smono (TEnv E \<rightarrow> TEnv E)"
    by (cases E) (simp add: env_id_scheme_def esingle_def)
  ultimately show ?thesis by simp
qed

corollary example_H6_let:
  assumes "\<lblot>z : env_id_scheme \<rho>\<^sub>1\<rblot> \<lblot>e : SVar \<delta>\<rblot> eprho \<rho> \<turnstile> M : \<E>"
  shows "\<lblot>z : SVar \<gamma>\<rblot> \<lblot>e : SVar \<delta>\<rblot> eprho \<rho> \<turnstile> mlet z (env_id e) M : \<E>"
proof -
  let ?\<Gamma> = "\<lblot>z : SVar \<gamma>\<rblot> \<lblot>e : SVar \<delta>\<rblot> eprho \<rho>"
  have "?\<Gamma> \<turnstile> env_id e : ug (smono (TEnv (Env fmempty \<rho>\<^sub>1) \<rightarrow> TEnv (Env fmempty \<rho>\<^sub>1)))"
    using \<rho>\<^sub>1 by (intro example_H6_env_id) simp
  moreover have "Inr \<rho>\<^sub>1 \<notin> Ftv_ep ?\<Gamma>"
    using \<rho>\<^sub>1 pv ze by (auto simp: fmlookup_ran'_iff split: if_splits)
  ultimately have "?\<Gamma> \<turnstile> env_id e :
      ug (sclose1 (Inr \<rho>\<^sub>1) (Inr \<rho>\<^sub>1) (smono (TEnv (Env fmempty \<rho>\<^sub>1) \<rightarrow> TEnv (Env fmempty \<rho>\<^sub>1))))"
    by (rule mltyping.TypeGen) simp_all
  then have "?\<Gamma> \<turnstile> env_id e : ug (env_id_scheme \<rho>\<^sub>1)"
    by (simp only: sclose1_env_id)
  then show ?thesis
    using assms by (rule let_typing) (use ze in simp)
qed

end

lemmas Example_H6 = env_id_def env_id_scheme_def example_H6_env_id example_H6 example_H6_inst
  example_H6_let

subsection \<open>Quantified tails\<close>

text \<open>Formalization only: the rules for quantified tails at work.  A variable that belongs to a
  quantified tail has every type (rules VarT and TypeInst), and the extension of a term whose
  type has a quantified tail without \<open>x\<close> is typed by rules TailInst, Extn and TailGen, as
  note H5 says.\<close>

lemma mltyping_VarT_inst:
  assumes "valid_ep (EP m (PAll X))" and "y |\<notin>| fmdom m" and "y |\<notin>| X" and "valid_ty A"
  shows "EP m (PAll X) \<turnstile> Var y : ug (smono A)"
proof -
  have "EP m (PAll X) \<turnstile> Var y : ug (SBnd 0)"
    using assms(1-3) by (rule mltyping.VarT)
  then have "EP m (PAll X) \<turnstile> Var y : ug (spinst (tsingle 0 A) {Inl 0} (SBnd 0))"
    using valid_inst_tsingle[OF assms(4)] by (rule mltyping.TypeInst)
  then show ?thesis by (simp add: tsingle_def)
qed

text \<open>Rule LamT: \<open>\<lambda>x.x\<close> in a context with a quantified tail that neither binds nor prohibits
  \<open>x\<close>.\<close>

lemma example_LamT:
  assumes "x |\<notin>| X" and "valid_ty A"
  shows "EP fmempty (PAll X) \<turnstile> Lam x (Var x) : ug (smono (A \<rightarrow> A))"
proof (rule mltyping.LamT)
  show "\<lblot>x : smono A\<rblot> (EP fmempty (PAll (finsert x X))) \<turnstile> Var x : ug (smono A)"
    by (rule mltyping.Var) (use assms in simp_all)
qed (use assms in simp_all)

lemma mltyping_Extn_PAll:
  assumes M: "\<Gamma> \<turnstile> M : ug \<sigma>" and N: "\<Gamma> \<turnstile> N : UEnv (EP m (PAll X))"
    and x: "x |\<notin>| fmdom m" "x |\<notin>| X"
  shows "\<Gamma> \<turnstile> Extn M x N : UEnv (EP (fmupd x \<sigma> m) (PAll (finsert x X)))"
proof -
  let ?V = "Ftv_ep \<Gamma> \<union> Ftv \<sigma> \<union> (\<Union>s \<in> fmran' m. Ftv s)"
  have fin: "finite ?V" by (auto simp: fmran'_alt_def)
  obtain \<rho>' where \<rho>': "Inr \<rho>' \<notin> ?V" and p: "pvar \<rho>' = finsert x X"
    by (rule fresh_evar_set[OF fin])
  let ?E = "Env (fmupd x (TVar 0) fmempty) \<rho>'"
  have "\<Gamma> \<turnstile> N : UEnv (EP (m ++\<^sub>f fmmap smono (ebinds ?E)) (PFree (erow ?E)))"
    using N by (rule mltyping.TailInst) (use p x in auto)
  moreover have "EP (m ++\<^sub>f fmmap smono (ebinds ?E)) (PFree (erow ?E)) = \<lblot>x : SVar 0\<rblot> EP m (PFree \<rho>')"
    by (simp add: fmmap_fmupd)
  ultimately have N': "\<Gamma> \<turnstile> N : UEnv (\<lblot>x : SVar 0\<rblot> EP m (PFree \<rho>'))"
    by simp
  have "\<Gamma> \<turnstile> Extn M x N : UEnv (\<lblot>x : \<sigma>\<rblot> EP m (PFree \<rho>'))"
    using M N' by (rule mltyping.Extn) (use x in simp)
  then have "\<Gamma> \<turnstile> Extn M x N : UEnv (EP (fmupd x \<sigma> m) (PFree \<rho>'))"
    by simp
  moreover have "Inr \<rho>' \<notin> Ftv_ep \<Gamma> \<union> (\<Union>s \<in> fmran' (fmupd x \<sigma> m). Ftv s)"
    using \<rho>' by (auto simp: fmlookup_ran'_iff split: if_splits)
  ultimately have "\<Gamma> \<turnstile> Extn M x N : UEnv (EP (fmupd x \<sigma> m) (PAll (pvar \<rho>')))"
    by (rule mltyping.TailGen)
  then show ?thesis
    using p by simp
qed

subsection \<open>The simple typing of the base session is contained in this system\<close>

text \<open>Formalization only: a typing \<open>E \<turnstile> M : A\<close> of the base session is a typing with the
  environment monotype \<open>E\<close> as an environment polytype, as in part 1.\<close>

theorem typing_imp_mltyping: "typing E M A \<Longrightarrow> ep_mono E \<turnstile> M : ug (smono A)"
proof (induction rule: typing.induct)
  case (Var x A E)
  then have "x |\<notin>| edom E" and "valid_env (\<lbrace>x : A\<rbrace> E)"
    by (simp_all add: valid_ext_def)
  then have "\<lblot>x : smono A\<rblot> ep_mono E \<turnstile> Var x : ug (smono A)"
    by (intro mltyping.Var) (simp_all flip: ep_mono_ext)
  then show ?case
    by (simp add: ep_mono_ext)
next
  case (Lam x A E M B C)
  then have "x |\<notin>| edom E" and "valid_ty C"
    by (simp_all add: valid_ext_iff)
  moreover have "\<lblot>x : smono A\<rblot> ep_mono E \<turnstile> M : ug (smono B)"
    using Lam.IH by (simp add: ep_mono_ext)
  ultimately have "\<lblot>x : smono C\<rblot> ep_mono E \<turnstile> Lam x M : ug (smono (A \<rightarrow> B))"
    by (intro mltyping.Lam) simp_all
  then show ?case
    by (simp add: ep_mono_ext)
next
  case (App E M A B N)
  then show ?case by (auto intro: mltyping.App)
next
  case (Id E)
  then show ?case by (simp add: mltyping.Id)
next
  case (Comp E N E' M A)
  then show ?case by (auto intro: mltyping.Comp)
next
  case (Extn E M A N x C E')
  then have "x |\<notin>| edom E'" by (simp add: valid_ext_iff)
  moreover have "ep_mono E \<turnstile> N : UEnv (\<lblot>x : smono C\<rblot> ep_mono E')"
    using Extn.IH(2) by (simp add: ep_mono_ext)
  ultimately have "ep_mono E \<turnstile> Extn M x N : UEnv (\<lblot>x : smono A\<rblot> ep_mono E')"
    using Extn.IH(1) by (intro mltyping.Extn) simp_all
  then show ?case
    by (simp add: ep_mono_ext)
qed

subsection \<open>Derived rules (formalization only)\<close>

text \<open>Formalization only, as in part 1: instantiating all bound variables of a type or of the
  bindings of an environment polytype (rules TypeInst and EnvInst repeated), closing several
  variables (rules TypeGen and EnvGen repeated), renaming the bound variables of a type or of
  the bindings, and renaming the bound variables of the bindings of the context.  The last two
  show that the names of the bound variables do not matter for \<open>\<turnstile>\<close>.  In part 2 all of them
  deal with both kinds of variables.\<close>

subsubsection \<open>Instantiating all bound variables\<close>

lemma Btv_spinst_subset: "Btv (spinst \<phi> S \<sigma>) \<subseteq> Btv \<sigma> - S"
  and Btv_env_spinst_subset: "Btv_env (spinst_env \<phi> S e) \<subseteq> Btv_env e - S"
proof (induction \<sigma> and e)
  case (SE m t)
  have tl: "stail_btv (tptail \<phi> S t) \<subseteq> Btv_env (SE m t) - S"
    by (cases t) auto
  have mr: "Btv s \<subseteq> Btv_env (SE m t) - S"
    if "s \<in> fmran' (fmmap (spinst \<phi> S) m ++\<^sub>f fmmap smono (ebinds (tpbinds \<phi> S t)))" for s
  proof -
    from that obtain x where lk: "fmlookup (fmmap (spinst \<phi> S) m ++\<^sub>f fmmap smono (ebinds (tpbinds \<phi> S t))) x = Some s"
      by (auto simp: fmlookup_ran'_iff)
    show ?thesis
    proof (cases "x |\<in>| edom (tpbinds \<phi> S t)")
      case True
      with lk obtain A where "s = smono A" by auto
      then show ?thesis by simp
    next
      case False
      with lk obtain s' where s': "fmlookup m x = Some s'" and s: "s = spinst \<phi> S s'" by auto
      have r: "s' \<in> fmran' m" using s' by (rule fmran'I)
      then have "Btv s \<subseteq> Btv s' - S" using SE.IH s by blast
      moreover have "Btv s' \<subseteq> Btv_env (SE m t)" using r by auto
      ultimately show ?thesis by blast
    qed
  qed
  show ?case using tl mr by (simp only: spinst_env.simps Btv_env_SE) blast
qed auto

lemma sover_same [simp]: "sover \<phi> S \<phi> = \<phi>"
  by (simp add: sover_def)

text \<open>Instantiating the bound variables one by one: a property that each instantiation of one
  bound variable keeps holds for the instance by \<open>\<phi>\<close>.\<close>

lemma spinst_all_induct:
  assumes "P \<sigma>" and step: "\<And>\<tau> w. P \<tau> \<Longrightarrow> P (spinst \<phi> {w} \<tau>)"
  shows "P (smono (sinst \<phi> \<sigma>))"
  using assms(1)
proof (induction "card (Btv \<sigma>)" arbitrary: \<sigma> rule: less_induct)
  case less
  show ?case
  proof (cases "Btv \<sigma> = {}")
    case True
    then obtain A where "\<sigma> = smono A" by (auto simp: Btv_empty_iff)
    with less.prems show ?thesis by simp
  next
    case False
    then obtain w where w: "w \<in> Btv \<sigma>" by blast
    let ?\<tau> = "spinst \<phi> {w} \<sigma>"
    have "Btv ?\<tau> \<subset> Btv \<sigma>"
      using Btv_spinst_subset[of \<phi> "{w}" \<sigma>] w by blast
    then have "card (Btv ?\<tau>) < card (Btv \<sigma>)"
      by (rule psubset_card_mono[OF finite_Btv])
    moreover have "P ?\<tau>" using less.prems by (rule step)
    ultimately have "P (smono (sinst \<phi> ?\<tau>))" by (rule less.hyps)
    then show ?thesis by (simp add: sinst_spinst)
  qed
qed

lemma mltyping_TypeInst_all:
  assumes "\<Gamma> \<turnstile> M : ug \<sigma>" and "valid_inst \<phi>"
  shows "\<Gamma> \<turnstile> M : ug (smono (sinst \<phi> \<sigma>))"
  using assms(1)
  by (rule spinst_all_induct[where P = "\<lambda>\<tau>. \<Gamma> \<turnstile> M : ug \<tau>"]) (rule mltyping.TypeInst[OF _ assms(2)])

lemma mltyping_EnvInst_bind:
  assumes "\<Gamma> \<turnstile> M : UEnv (\<lblot>x : \<sigma>\<rblot> \<Gamma>')" and "x |\<notin>| epdom \<Gamma>'" and "valid_inst \<phi>"
  shows "\<Gamma> \<turnstile> M : UEnv (\<lblot>x : smono (sinst \<phi> \<sigma>)\<rblot> \<Gamma>')"
  using assms(1)
  by (rule spinst_all_induct[where P = "\<lambda>\<tau>. \<Gamma> \<turnstile> M : UEnv (\<lblot>x : \<tau>\<rblot> \<Gamma>')"])
    (rule mltyping.EnvInst[OF _ assms(2,3)])

subsubsection \<open>All bindings of an environment polytype\<close>

lemma all_fmlookup_map_keys_iff [simp]:
  "(\<forall>x s. (\<exists>z. fmlookup m x = Some z \<and> f x z = s) \<longrightarrow> P s) \<longleftrightarrow> (\<forall>x z. fmlookup m x = Some z \<longrightarrow> P (f x z))"
  by blast

lemma fmmap_keys_fmupd': "fmmap_keys f (fmupd x v m) = fmupd x (f x v) (fmmap_keys f m)"
  by (rule fmap_ext) simp

lemma ep_split_lookup: "fmlookup m k = Some \<sigma> \<Longrightarrow> EP m T = \<lblot>k : \<sigma>\<rblot> (EP (fmdrop k m) T)"
  by (simp, rule fmap_ext) auto

lemma ep_upd_drop: "\<lblot>k : \<tau>\<rblot> (EP (fmdrop k m) T) = EP (fmupd k \<tau> m) T"
  by (simp, rule fmap_ext) simp

lemma mltyping_EnvInst_all:
  assumes M: "\<Gamma> \<turnstile> M : UEnv (EP m T)" and f: "\<And>x. valid_inst (\<phi>s x)"
  shows "\<Gamma> \<turnstile> M : UEnv (EP (fmmap_keys (\<lambda>x \<sigma>. smono (sinst (\<phi>s x) \<sigma>)) m) T)"
proof -
  define F where "F K = fmmap_keys (\<lambda>x \<sigma>. if x \<in> K then smono (sinst (\<phi>s x) \<sigma>) else \<sigma>) m" for K
  have step: "\<Gamma> \<turnstile> M : UEnv (EP (F K) T)" if "finite K" for K
    using that
  proof (induction K)
    case empty
    have "F {} = m"
      by (rule fmap_ext) (simp add: F_def option.map_ident)
    with M show ?case by simp
  next
    case (insert k K)
    show ?case
    proof (cases "fmlookup m k")
      case None
      have "F (insert k K) = F K"
      proof (rule fmap_ext)
        fix x
        show "fmlookup (F (insert k K)) x = fmlookup (F K) x"
          using None by (cases "x = k") (auto simp: F_def)
      qed
      with insert.IH show ?thesis by simp
    next
      case (Some \<sigma>)
      have lk: "fmlookup (F K) k = Some \<sigma>"
        using Some insert.hyps(2) by (simp add: F_def)
      have "\<Gamma> \<turnstile> M : UEnv (\<lblot>k : \<sigma>\<rblot> (EP (fmdrop k (F K)) T))"
        using insert.IH ep_split_lookup[OF lk] by simp
      then have "\<Gamma> \<turnstile> M : UEnv (\<lblot>k : smono (sinst (\<phi>s k) \<sigma>)\<rblot> (EP (fmdrop k (F K)) T))"
        by (rule mltyping_EnvInst_bind) (simp_all add: f)
      moreover have "\<lblot>k : smono (sinst (\<phi>s k) \<sigma>)\<rblot> (EP (fmdrop k (F K)) T) = EP (F (insert k K)) T"
        unfolding ep_upd_drop by (simp, rule fmap_ext) (use Some in \<open>auto simp: F_def\<close>)
      ultimately show ?thesis by simp
    qed
  qed
  have "F (fset (fmdom m)) = fmmap_keys (\<lambda>x \<sigma>. smono (sinst (\<phi>s x) \<sigma>)) m"
  proof (rule fmap_ext)
    fix x
    show "fmlookup (F (fset (fmdom m))) x = fmlookup (fmmap_keys (\<lambda>x \<sigma>. smono (sinst (\<phi>s x) \<sigma>)) m) x"
      by (cases "fmlookup m x") (auto simp: F_def fmlookup_dom_iff)
  qed
  with step[of "fset (fmdom m)"] show ?thesis by simp
qed

subsubsection \<open>Closing several variables\<close>

lemma sclose_map_cong:
  "(\<And>\<beta>. Inl \<beta> \<in> Ftv \<sigma> \<Longrightarrow> g \<beta> = g' \<beta>) \<Longrightarrow> (\<And>\<rho>. Inr \<rho> \<in> Ftv \<sigma> \<Longrightarrow> h \<rho> = h' \<rho>) \<Longrightarrow>
    sclose_map g h \<sigma> = sclose_map g' h' \<sigma>"
  and sclose_map_env_cong:
  "(\<And>\<beta>. Inl \<beta> \<in> Ftv_env e \<Longrightarrow> g \<beta> = g' \<beta>) \<Longrightarrow> (\<And>\<rho>. Inr \<rho> \<in> Ftv_env e \<Longrightarrow> h \<rho> = h' \<rho>) \<Longrightarrow>
    sclose_map_env g h e = sclose_map_env g' h' e"
proof (induction \<sigma> and e)
  case (SE m t)
  have "fmmap (sclose_map g h) m = fmmap (sclose_map g' h') m"
  proof (rule fmap.map_cong0)
    fix s
    assume s: "s \<in> fmran' m"
    show "sclose_map g h s = sclose_map g' h' s"
      by (rule SE.IH[OF s]) (use s SE.prems in auto)
  qed
  moreover have "sclose_tail h t = sclose_tail h' t"
    using SE.prems by (cases t) auto
  ultimately show ?case by simp
qed auto

text \<open>Closing after closing is closing with the combined maps.\<close>

lemma sclose_map_sclose_map:
  "sclose_map g\<^sub>1 h\<^sub>1 (sclose_map g\<^sub>2 h\<^sub>2 \<sigma>) = sclose_map (g\<^sub>1 ++ g\<^sub>2) (h\<^sub>1 ++ h\<^sub>2) \<sigma>"
  and sclose_map_env_sclose_map_env:
  "sclose_map_env g\<^sub>1 h\<^sub>1 (sclose_map_env g\<^sub>2 h\<^sub>2 e) = sclose_map_env (g\<^sub>1 ++ g\<^sub>2) (h\<^sub>1 ++ h\<^sub>2) e"
proof (induction \<sigma> and e)
  case (SVar \<beta>)
  then show ?case by (simp add: map_add_def split: option.split)
next
  case (SE m t)
  have "fmmap (\<lambda>s. sclose_map g\<^sub>1 h\<^sub>1 (sclose_map g\<^sub>2 h\<^sub>2 s)) m = fmmap (sclose_map (g\<^sub>1 ++ g\<^sub>2) (h\<^sub>1 ++ h\<^sub>2)) m"
    by (rule fmap.map_cong0) (rule SE.IH)
  moreover have "sclose_tail h\<^sub>1 (sclose_tail h\<^sub>2 t) = sclose_tail (h\<^sub>1 ++ h\<^sub>2) t"
    by (cases t) (simp_all add: map_add_def split: option.split)
  ultimately show ?case by (simp add: fmap.map_comp o_def)
qed simp_all

text \<open>Closing variables one by one: a property that each closing of one variable (with the side
  conditions of rules TypeGen and EnvGen for a set \<open>F\<close> of variables that must stay free) keeps
  holds for the closing by \<open>g\<close> and \<open>h\<close>.  The closed free variables must not be in \<open>F\<close>, their
  names must be different and not bound in \<open>\<sigma>\<close>, and \<open>h\<close> must keep \<open>PVar\<close>.\<close>

lemma sclose_map_induct:
  assumes P: "P \<sigma>"
    and step: "\<And>\<tau> v w. P \<tau> \<Longrightarrow> v \<notin> F \<Longrightarrow> gen_name_ok v w \<Longrightarrow> w \<notin> Btv \<tau> \<Longrightarrow> P (sclose1 v w \<tau>)"
    and ph: "pvar_keep h"
    and inj: "\<And>v v' w. v \<in> Ftv \<sigma> \<Longrightarrow> v' \<in> Ftv \<sigma> \<Longrightarrow> cl_name g h v = Some w \<Longrightarrow>
      cl_name g h v' = Some w \<Longrightarrow> v = v'"
    and fr: "\<And>v. v \<in> Ftv \<sigma> \<Longrightarrow> cl_name g h v \<noteq> None \<Longrightarrow> v \<notin> F"
    and nb: "\<And>v w. v \<in> Ftv \<sigma> \<Longrightarrow> cl_name g h v = Some w \<Longrightarrow> w \<notin> Btv \<sigma>"
  shows "P (sclose_map g h \<sigma>)"
proof -
  define gD where "gD D \<beta> = (if Inl \<beta> \<in> D then g \<beta> else None)" for D :: "(tvar + evar) set" and \<beta>
  define hD where "hD D \<rho> = (if Inr \<rho> \<in> D then h \<rho> else None)" for D :: "(tvar + evar) set" and \<rho>
  let ?C = "{v \<in> Ftv \<sigma>. cl_name g h v \<noteq> None}"
  have cl_D: "cl_name (gD D) (hD D) v = (if v \<in> D then cl_name g h v else None)" for D v
    by (cases v) (auto simp: gD_def hD_def)
  have main: "P (sclose_map (gD D) (hD D) \<sigma>)" if "finite D" "D \<subseteq> ?C" for D
    using that
  proof (induction D rule: finite_induct)
    case empty
    have "sclose_map (gD {}) (hD {}) \<sigma> = \<sigma>"
      by (rule sclose_map_idle) (simp_all add: gD_def hD_def)
    with P show ?case by simp
  next
    case (insert v D)
    then have v: "v \<in> Ftv \<sigma>" "cl_name g h v \<noteq> None" and D: "D \<subseteq> ?C" by auto
    then obtain w where w: "cl_name g h v = Some w" by auto
    have IH: "P (sclose_map (gD D) (hD D) \<sigma>)" using insert.IH D by simp
    have ok: "gen_name_ok v w"
    proof (cases v)
      case (Inl \<beta>)
      with w show ?thesis by auto
    next
      case (Inr \<rho>)
      with w obtain \<rho>' where "h \<rho> = Some \<rho>'" "w = Inr \<rho>'" by auto
      with Inr ph show ?thesis by (simp add: pvar_keep_def)
    qed
    have nw: "w \<notin> Btv (sclose_map (gD D) (hD D) \<sigma>)"
    proof
      assume "w \<in> Btv (sclose_map (gD D) (hD D) \<sigma>)"
      then consider "w \<in> Btv \<sigma>" | v' where "v' \<in> Ftv \<sigma>" "cl_name (gD D) (hD D) v' = Some w"
        by (auto simp: Btv_sclose_map)
      then show False
      proof cases
        case 1
        with nb[OF v(1) w] show False by blast
      next
        case (2 v')
        then have "v' \<in> D" "cl_name g h v' = Some w"
          by (simp_all add: cl_D split: if_splits)
        with inj[OF v(1) 2(1) w] insert.hyps(2) show False by auto
      qed
    qed
    have "P (sclose1 v w (sclose_map (gD D) (hD D) \<sigma>))"
      using IH fr[OF v] ok nw by (rule step)
    moreover have "sclose1 v w (sclose_map (gD D) (hD D) \<sigma>) = sclose_map (gD (insert v D)) (hD (insert v D)) \<sigma>"
    proof -
      have tm: "sclose1_tmap v w ++ gD D = gD (insert v D)"
      proof (rule ext)
        fix \<beta>
        show "(sclose1_tmap v w ++ gD D) \<beta> = gD (insert v D) \<beta>"
          using w insert.hyps(2) by (cases v; cases w) (auto simp: gD_def map_add_def split: option.split)
      qed
      have em: "sclose1_emap v w ++ hD D = hD (insert v D)"
      proof (rule ext)
        fix \<rho>
        show "(sclose1_emap v w ++ hD D) \<rho> = hD (insert v D) \<rho>"
          using w insert.hyps(2) by (cases v; cases w) (auto simp: hD_def map_add_def split: option.split)
      qed
      show ?thesis
        unfolding sclose1_def sclose_map_sclose_map tm em ..
    qed
    ultimately show ?case by simp
  qed
  have "sclose_map g h \<sigma> = sclose_map (gD ?C) (hD ?C) \<sigma>"
    by (rule sclose_map_cong) (auto simp: gD_def hD_def)
  moreover have "finite ?C"
    by (rule finite_subset[of _ "Ftv \<sigma>"]) auto
  then have "P (sclose_map (gD ?C) (hD ?C) \<sigma>)"
    by (rule main) simp
  ultimately show ?thesis by simp
qed

lemma mltyping_TypeGen_map:
  assumes M: "\<Gamma> \<turnstile> M : ug \<sigma>" and ph: "pvar_keep h"
    and inj: "\<And>v v' w. v \<in> Ftv \<sigma> \<Longrightarrow> v' \<in> Ftv \<sigma> \<Longrightarrow> cl_name g h v = Some w \<Longrightarrow>
      cl_name g h v' = Some w \<Longrightarrow> v = v'"
    and fr: "\<And>v. v \<in> Ftv \<sigma> \<Longrightarrow> cl_name g h v \<noteq> None \<Longrightarrow> v \<notin> Ftv_ep \<Gamma>"
    and nb: "\<And>v w. v \<in> Ftv \<sigma> \<Longrightarrow> cl_name g h v = Some w \<Longrightarrow> w \<notin> Btv \<sigma>"
  shows "\<Gamma> \<turnstile> M : ug (sclose_map g h \<sigma>)"
  by (rule sclose_map_induct[where P = "\<lambda>\<tau>. \<Gamma> \<turnstile> M : ug \<tau>" and F = "Ftv_ep \<Gamma>", OF M _ ph inj fr nb])
    (rule mltyping.TypeGen)

lemma mltyping_EnvGen_map:
  assumes M: "\<Gamma> \<turnstile> M : UEnv (\<lblot>x : \<sigma>\<rblot> \<Gamma>')" and x: "x |\<notin>| epdom \<Gamma>'" and ph: "pvar_keep h"
    and inj: "\<And>v v' w. v \<in> Ftv \<sigma> \<Longrightarrow> v' \<in> Ftv \<sigma> \<Longrightarrow> cl_name g h v = Some w \<Longrightarrow>
      cl_name g h v' = Some w \<Longrightarrow> v = v'"
    and fr: "\<And>v. v \<in> Ftv \<sigma> \<Longrightarrow> cl_name g h v \<noteq> None \<Longrightarrow> v \<notin> Ftv_ep \<Gamma> \<union> Ftv_ep \<Gamma>'"
    and nb: "\<And>v w. v \<in> Ftv \<sigma> \<Longrightarrow> cl_name g h v = Some w \<Longrightarrow> w \<notin> Btv \<sigma>"
  shows "\<Gamma> \<turnstile> M : UEnv (\<lblot>x : sclose_map g h \<sigma>\<rblot> \<Gamma>')"
  by (rule sclose_map_induct[where P = "\<lambda>\<tau>. \<Gamma> \<turnstile> M : UEnv (\<lblot>x : \<tau>\<rblot> \<Gamma>')"
        and F = "Ftv_ep \<Gamma> \<union> Ftv_ep \<Gamma>'", OF M _ ph inj fr nb])
    (rule mltyping.EnvGen[OF _ x])

lemma mltyping_EnvGen_all:
  assumes M: "\<Gamma> \<turnstile> M : UEnv (EP m T)"
    and ph: "\<And>x. pvar_keep (hs x)"
    and inj: "\<And>x \<sigma> v v' w. fmlookup m x = Some \<sigma> \<Longrightarrow> v \<in> Ftv \<sigma> \<Longrightarrow> v' \<in> Ftv \<sigma> \<Longrightarrow>
      cl_name (gs x) (hs x) v = Some w \<Longrightarrow> cl_name (gs x) (hs x) v' = Some w \<Longrightarrow> v = v'"
    and fr: "\<And>x \<sigma> v. fmlookup m x = Some \<sigma> \<Longrightarrow> v \<in> Ftv \<sigma> \<Longrightarrow> cl_name (gs x) (hs x) v \<noteq> None \<Longrightarrow>
      v \<notin> Ftv_ep \<Gamma> \<union> eptail_ftv T \<and> (\<forall>y \<tau>. y \<noteq> x \<longrightarrow> fmlookup m y = Some \<tau> \<longrightarrow> v \<notin> Ftv \<tau>)"
    and nb: "\<And>x \<sigma> v w. fmlookup m x = Some \<sigma> \<Longrightarrow> v \<in> Ftv \<sigma> \<Longrightarrow> cl_name (gs x) (hs x) v = Some w \<Longrightarrow>
      w \<notin> Btv \<sigma>"
  shows "\<Gamma> \<turnstile> M : UEnv (EP (fmmap_keys (\<lambda>x \<sigma>. sclose_map (gs x) (hs x) \<sigma>) m) T)"
proof -
  define F where "F K = fmmap_keys (\<lambda>x \<sigma>. if x \<in> K then sclose_map (gs x) (hs x) \<sigma> else \<sigma>) m" for K
  have Ftv_F: "Ftv \<tau>' \<subseteq> Ftv \<tau>" if "fmlookup (F K) y = Some \<tau>'" "fmlookup m y = Some \<tau>" for K y \<tau> \<tau>'
    using that by (auto simp: F_def split: if_splits)
  have step: "\<Gamma> \<turnstile> M : UEnv (EP (F K) T)" if "finite K" for K
    using that
  proof (induction K)
    case empty
    have "F {} = m"
      by (rule fmap_ext) (simp add: F_def option.map_ident)
    with M show ?case by simp
  next
    case (insert k K)
    show ?case
    proof (cases "fmlookup m k")
      case None
      have "F (insert k K) = F K"
      proof (rule fmap_ext)
        fix x
        show "fmlookup (F (insert k K)) x = fmlookup (F K) x"
          using None by (cases "x = k") (auto simp: F_def)
      qed
      with insert.IH show ?thesis by simp
    next
      case (Some \<sigma>)
      have lk: "fmlookup (F K) k = Some \<sigma>"
        using Some insert.hyps(2) by (simp add: F_def)
      have "\<Gamma> \<turnstile> M : UEnv (\<lblot>k : \<sigma>\<rblot> (EP (fmdrop k (F K)) T))"
        using insert.IH ep_split_lookup[OF lk] by simp
      then have "\<Gamma> \<turnstile> M : UEnv (\<lblot>k : sclose_map (gs k) (hs k) \<sigma>\<rblot> (EP (fmdrop k (F K)) T))"
      proof (rule mltyping_EnvGen_map)
        show "pvar_keep (hs k)" by (rule ph)
        show "v = v'" if "v \<in> Ftv \<sigma>" "v' \<in> Ftv \<sigma>" "cl_name (gs k) (hs k) v = Some w"
          "cl_name (gs k) (hs k) v' = Some w" for v v' w
          using inj[OF Some that] .
        show "v \<notin> Ftv_ep \<Gamma> \<union> Ftv_ep (EP (fmdrop k (F K)) T)"
          if v: "v \<in> Ftv \<sigma>" "cl_name (gs k) (hs k) v \<noteq> None" for v
        proof -
          have "v \<notin> Ftv_ep \<Gamma> \<union> eptail_ftv T" and other: "\<And>y \<tau>. y \<noteq> k \<Longrightarrow> fmlookup m y = Some \<tau> \<Longrightarrow> v \<notin> Ftv \<tau>"
            using fr[OF Some v] by blast+
          moreover have "v \<notin> (\<Union>s \<in> fmran' (fmdrop k (F K)). Ftv s)"
          proof
            assume "v \<in> (\<Union>s \<in> fmran' (fmdrop k (F K)). Ftv s)"
            then obtain y \<tau>' where y: "y \<noteq> k" "fmlookup (F K) y = Some \<tau>'" "v \<in> Ftv \<tau>'"
              by (auto simp: fmlookup_ran'_iff split: if_splits)
            then obtain \<tau> where \<tau>: "fmlookup m y = Some \<tau>"
              by (auto simp: F_def)
            with y Ftv_F[OF y(2) \<tau>] other show False by blast
          qed
          ultimately show ?thesis by simp
        qed
        show "w \<notin> Btv \<sigma>" if "v \<in> Ftv \<sigma>" "cl_name (gs k) (hs k) v = Some w" for v w
          using nb[OF Some that] .
      qed simp
      moreover have "\<lblot>k : sclose_map (gs k) (hs k) \<sigma>\<rblot> (EP (fmdrop k (F K)) T) = EP (F (insert k K)) T"
        unfolding ep_upd_drop by (simp, rule fmap_ext) (use Some in \<open>auto simp: F_def\<close>)
      ultimately show ?thesis by simp
    qed
  qed
  have "F (fset (fmdom m)) = fmmap_keys (\<lambda>x \<sigma>. sclose_map (gs x) (hs x) \<sigma>) m"
  proof (rule fmap_ext)
    fix x
    show "fmlookup (F (fset (fmdom m))) x = fmlookup (fmmap_keys (\<lambda>x \<sigma>. sclose_map (gs x) (hs x) \<sigma>) m) x"
      by (cases "fmlookup m x") (auto simp: F_def fmlookup_dom_iff)
  qed
  with step[of "fset (fmdom m)"] show ?thesis by simp
qed

subsubsection \<open>Fresh variables\<close>

text \<open>Fresh general type variables are taken above a finite set of used ones (\<open>fresh_tvar\<close>, as
  in part 1).  A fresh environment type variable keeps the prohibited variables:
  \<open>fresh_ev Y j \<rho>\<close> has \<open>PVar(\<rho>)\<close>, is not in the finite set \<open>Y\<close>, and is different for different
  \<open>j\<close> or \<open>\<rho>\<close>.\<close>

definition fresh_tvar :: "tvar set \<Rightarrow> nat \<Rightarrow> tvar" where
  "fresh_tvar X i = Suc (Max (insert 0 X)) + i"

lemma fresh_tvar_notin: "finite X \<Longrightarrow> fresh_tvar X i \<notin> X"
proof
  assume "finite X" and "fresh_tvar X i \<in> X"
  then have "fresh_tvar X i \<le> Max (insert 0 X)" by simp
  then show False by (simp add: fresh_tvar_def)
qed

lemma inj_fresh_tvar: "inj (fresh_tvar X)"
  by (rule injI) (simp add: fresh_tvar_def)

definition fresh_ev :: "evar set \<Rightarrow> nat \<Rightarrow> evar \<Rightarrow> evar" where
  "fresh_ev Y j \<rho> = (case \<rho> of EVar X n \<Rightarrow> EVar X (Suc (Max (insert 0 {k. EVar X k \<in> Y})) + prod_encode (j, n)))"

lemma pvar_fresh_ev [simp]: "pvar (fresh_ev Y j \<rho>) = pvar \<rho>"
  by (cases \<rho>) (simp add: fresh_ev_def)

lemma fresh_ev_notin: "finite Y \<Longrightarrow> fresh_ev Y j \<rho> \<notin> Y"
proof
  assume fin: "finite Y" and mem: "fresh_ev Y j \<rho> \<in> Y"
  obtain X n where \<rho>: "\<rho> = EVar X n" by (cases \<rho>)
  let ?K = "{k. EVar X k \<in> Y}"
  have "finite ?K"
    using finite_vimageI[OF fin, of "EVar X"] by (simp add: vimage_def inj_def)
  moreover have "Suc (Max (insert 0 ?K)) + prod_encode (j, n) \<in> ?K"
    using mem \<rho> by (simp add: fresh_ev_def)
  ultimately have "Suc (Max (insert 0 ?K)) + prod_encode (j, n) \<le> Max (insert 0 ?K)"
    by simp
  then show False by simp
qed

lemma fresh_ev_inject [simp]: "fresh_ev Y j \<rho> = fresh_ev Y j' \<rho>' \<longleftrightarrow> j = j' \<and> \<rho> = \<rho>'"
proof
  assume eq: "fresh_ev Y j \<rho> = fresh_ev Y j' \<rho>'"
  obtain X n X' n' where \<rho>: "\<rho> = EVar X n" and \<rho>': "\<rho>' = EVar X' n'" by (cases \<rho>; cases \<rho>')
  from eq \<rho> \<rho>' show "j = j' \<and> \<rho> = \<rho>'" by (auto simp: fresh_ev_def)
qed simp

lemma finite_Inl_set [simp]: "finite V \<Longrightarrow> finite {\<alpha>. Inl \<alpha> \<in> V}"
  and finite_Inr_set [simp]: "finite V \<Longrightarrow> finite {\<rho>. Inr \<rho> \<in> V}"
  using finite_vimageI[of V Inl] finite_vimageI[of V Inr] by (simp_all add: vimage_def)

text \<open>Instantiating the bound variables of a scheme by fresh variables and closing these again,
  with other names, renames the bound variables.  \<open>a\<close> and \<open>b\<close> give the fresh variables, which
  are outside a set \<open>Y\<close> that contains the free type variables of \<open>\<sigma>\<close>; \<open>b\<close> keeps \<open>PVar\<close>.  \<open>G\<close> and
  \<open>H\<close> close the fresh variables to the names \<open>g i\<close> and \<open>k \<rho>\<close>.\<close>

lemma ftv_sinst_subset: "ftv (sinst \<phi> \<sigma>) \<subseteq> Ftv \<sigma> \<union> (\<Union>v \<in> Btv \<sigma>. ftv (vimg \<phi> v))"
  and ftv_env_sinst_env_subset: "ftv_env (sinst_env \<phi> e) \<subseteq> Ftv_env e \<union> (\<Union>v \<in> Btv_env e. ftv (vimg \<phi> v))"
proof (induction \<sigma> and e)
  case (SE m t)
  let ?R = "Ftv_env (SE m t) \<union> (\<Union>v \<in> Btv_env (SE m t). ftv (vimg \<phi> v))"
  have tl: "ftv_env (tinst \<phi> t) \<subseteq> ?R"
  proof (cases t)
    case (TBnd \<rho>)
    then have "ftv_env (tinst \<phi> t) = ftv (vimg \<phi> (Inr \<rho>))" by simp
    moreover have "Inr \<rho> \<in> Btv_env (SE m t)" using TBnd by simp
    ultimately show ?thesis by blast
  qed simp
  show "ftv_env (sinst_env \<phi> (SE m t)) \<subseteq> ?R"
  proof
    fix v
    assume "v \<in> ftv_env (sinst_env \<phi> (SE m t))"
    then have "v = Inr (erow (tinst \<phi> t)) \<or>
        (\<exists>x A. fmlookup (fmmap (sinst \<phi>) m ++\<^sub>f ebinds (tinst \<phi> t)) x = Some A \<and> v \<in> ftv A)"
      by (simp only: sinst_env.simps ftv_env_iff)
    then show "v \<in> ?R"
    proof
      assume "v = Inr (erow (tinst \<phi> t))"
      moreover have "Inr (erow (tinst \<phi> t)) \<in> ftv_env (tinst \<phi> t)"
        by (cases "tinst \<phi> t") simp
      ultimately show ?thesis using tl by blast
    next
      assume "\<exists>x A. fmlookup (fmmap (sinst \<phi>) m ++\<^sub>f ebinds (tinst \<phi> t)) x = Some A \<and> v \<in> ftv A"
      then obtain x A where lk: "fmlookup (fmmap (sinst \<phi>) m ++\<^sub>f ebinds (tinst \<phi> t)) x = Some A"
        and vA: "v \<in> ftv A"
        by blast
      show ?thesis
      proof (cases "x |\<in>| edom (tinst \<phi> t)")
        case True
        with lk have "elookup (tinst \<phi> t) x = Some A" by simp
        then have "ftv A \<subseteq> ftv_env (tinst \<phi> t)" by (rule ftv_elookup_subset)
        with vA tl show ?thesis by blast
      next
        case False
        with lk obtain s where s: "fmlookup m x = Some s" and A: "A = sinst \<phi> s" by auto
        have r: "s \<in> fmran' m" using s by (rule fmran'I)
        then have "ftv A \<subseteq> Ftv s \<union> (\<Union>v \<in> Btv s. ftv (vimg \<phi> v))" using SE.IH A by blast
        moreover have "Ftv s \<subseteq> Ftv_env (SE m t)" "Btv s \<subseteq> Btv_env (SE m t)" using r by auto
        ultimately show ?thesis using vA by blast
      qed
    qed
  qed
qed auto

lemma ftv_sinst_fresh:
  assumes "v \<in> ftv (sinst (\<lambda>i. TVar (a i), \<lambda>\<rho>. Env fmempty (b \<rho>)) \<sigma>)"
  shows "v \<in> Ftv \<sigma> \<or> (\<exists>i. Inl i \<in> Btv \<sigma> \<and> v = Inl (a i)) \<or> (\<exists>\<rho>. Inr \<rho> \<in> Btv \<sigma> \<and> v = Inr (b \<rho>))"
proof -
  have "v \<in> Ftv \<sigma> \<or> (\<exists>u \<in> Btv \<sigma>. v \<in> ftv (vimg (\<lambda>i. TVar (a i), \<lambda>\<rho>. Env fmempty (b \<rho>)) u))"
    using assms ftv_sinst_subset by blast
  then show ?thesis
  proof
    assume "\<exists>u \<in> Btv \<sigma>. v \<in> ftv (vimg (\<lambda>i. TVar (a i), \<lambda>\<rho>. Env fmempty (b \<rho>)) u)"
    then obtain u where u: "u \<in> Btv \<sigma>" and vu: "v \<in> ftv (vimg (\<lambda>i. TVar (a i), \<lambda>\<rho>. Env fmempty (b \<rho>)) u)"
      by blast
    show ?thesis
    proof (cases u)
      case (Inl i)
      with u vu show ?thesis by auto
    next
      case (Inr \<rho>)
      with u vu show ?thesis by auto
    qed
  qed simp
qed

lemma sclose_map_sinst_rename:
  "(\<And>i. Inl i \<in> Btv \<sigma> \<Longrightarrow> g (a i) = Some (G i)) \<Longrightarrow> (\<And>\<rho>. Inr \<rho> \<in> Btv \<sigma> \<Longrightarrow> h (b \<rho>) = Some (K \<rho>)) \<Longrightarrow>
    (\<And>\<beta>. Inl \<beta> \<in> Ftv \<sigma> \<Longrightarrow> g \<beta> = None) \<Longrightarrow> (\<And>\<rho>. Inr \<rho> \<in> Ftv \<sigma> \<Longrightarrow> h \<rho> = None) \<Longrightarrow>
    sclose_map g h (smono (sinst (\<lambda>i. TVar (a i), \<lambda>\<rho>. Env fmempty (b \<rho>)) \<sigma>)) = srename G K \<sigma>"
  and sclose_map_env_sinst_rename:
  "(\<And>i. Inl i \<in> Btv_env e \<Longrightarrow> g (a i) = Some (G i)) \<Longrightarrow> (\<And>\<rho>. Inr \<rho> \<in> Btv_env e \<Longrightarrow> h (b \<rho>) = Some (K \<rho>)) \<Longrightarrow>
    (\<And>\<beta>. Inl \<beta> \<in> Ftv_env e \<Longrightarrow> g \<beta> = None) \<Longrightarrow> (\<And>\<rho>. Inr \<rho> \<in> Ftv_env e \<Longrightarrow> h \<rho> = None) \<Longrightarrow>
    sclose_map_env g h (smono_env (sinst_env (\<lambda>i. TVar (a i), \<lambda>\<rho>. Env fmempty (b \<rho>)) e)) = srename_env G K e"
proof (induction \<sigma> and e)
  case (SE m t)
  let ?\<phi> = "(\<lambda>i. TVar (a i), \<lambda>\<rho>. Env fmempty (b \<rho>))"
  have "fmmap (\<lambda>s. sclose_map g h (smono (sinst ?\<phi> s))) m = fmmap (srename G K) m"
  proof (rule fmap.map_cong0)
    fix s
    assume s: "s \<in> fmran' m"
    have FS: "Ftv s \<subseteq> Ftv_env (SE m t)" and BS: "Btv s \<subseteq> Btv_env (SE m t)"
      using s by auto
    show "sclose_map g h (smono (sinst ?\<phi> s)) = srename G K s"
      by (rule SE.IH[OF s]) (use FS BS SE.prems in blast)+
  qed
  moreover have "sclose_tail h (TFree (erow (tinst ?\<phi> t))) = srename_tail K t"
    using SE.prems by (cases t) auto
  ultimately show ?case
    by (cases t) (simp_all add: fmap.map_comp o_def)
qed (auto split: option.split)

text \<open>The facts for rules TypeGen and EnvGen when the fresh variables of a fresh instance are
  closed again, with the new names.\<close>

lemma fresh_close:
  assumes pb: "\<And>\<rho>. pvar (b \<rho>) = pvar \<rho>"
    and aY: "\<And>i. Inl (a i) \<notin> Y" and bY: "\<And>\<rho>. Inr (b \<rho>) \<notin> Y" and FY: "Ftv \<sigma> \<subseteq> Y"
    and ig: "inj_on g {i. Inl i \<in> Btv \<sigma>}" and ik: "inj_on k {\<rho>. Inr \<rho> \<in> Btv \<sigma>}" and pk: "pvar_keep_fun k"
    and Ga: "\<And>i. G (a i) = Some (g i)" and Gn: "\<And>\<beta>. \<beta> \<notin> range a \<Longrightarrow> G \<beta> = None"
    and Hb: "\<And>\<rho>. H (b \<rho>) = Some (k \<rho>)" and Hn: "\<And>\<rho>. \<rho> \<notin> range b \<Longrightarrow> H \<rho> = None"
  shows "pvar_keep H"
    and "\<And>v v' w. v \<in> Ftv (smono (sinst (\<lambda>i. TVar (a i), \<lambda>\<rho>. Env fmempty (b \<rho>)) \<sigma>)) \<Longrightarrow>
      v' \<in> Ftv (smono (sinst (\<lambda>i. TVar (a i), \<lambda>\<rho>. Env fmempty (b \<rho>)) \<sigma>)) \<Longrightarrow>
      cl_name G H v = Some w \<Longrightarrow> cl_name G H v' = Some w \<Longrightarrow> v = v'"
    and "\<And>v. v \<in> Ftv (smono (sinst (\<lambda>i. TVar (a i), \<lambda>\<rho>. Env fmempty (b \<rho>)) \<sigma>)) \<Longrightarrow>
      cl_name G H v \<noteq> None \<Longrightarrow> (\<exists>i. v = Inl (a i)) \<or> (\<exists>\<rho>. v = Inr (b \<rho>))"
    and "\<And>v. v \<in> Ftv (smono (sinst (\<lambda>i. TVar (a i), \<lambda>\<rho>. Env fmempty (b \<rho>)) \<sigma>)) \<Longrightarrow>
      v \<in> Y \<or> (\<exists>i. v = Inl (a i)) \<or> (\<exists>\<rho>. v = Inr (b \<rho>))"
    and "sclose_map G H (smono (sinst (\<lambda>i. TVar (a i), \<lambda>\<rho>. Env fmempty (b \<rho>)) \<sigma>)) = srename g k \<sigma>"
proof -
  let ?A = "sinst (\<lambda>i. TVar (a i), \<lambda>\<rho>. Env fmempty (b \<rho>)) \<sigma>"
  show "pvar_keep H"
    unfolding pvar_keep_def
  proof (intro allI impI)
    fix \<rho>' \<rho>''
    assume H: "H \<rho>' = Some \<rho>''"
    have "\<rho>' \<in> range b"
    proof (rule ccontr)
      assume "\<rho>' \<notin> range b"
      then have "H \<rho>' = None" by (rule Hn)
      with H show False by simp
    qed
    then obtain \<rho> where \<rho>: "\<rho>' = b \<rho>" by blast
    with H Hb have "\<rho>'' = k \<rho>" by simp
    with \<rho> pk pb show "pvar \<rho>'' = pvar \<rho>'" by (simp add: pvar_keep_fun_def)
  qed
  have fresh: "v \<in> Ftv \<sigma> \<or> (\<exists>i. Inl i \<in> Btv \<sigma> \<and> v = Inl (a i)) \<or> (\<exists>\<rho>. Inr \<rho> \<in> Btv \<sigma> \<and> v = Inr (b \<rho>))"
    if "v \<in> Ftv (smono ?A)" for v
    using that by (intro ftv_sinst_fresh) simp
  have cl: "(\<exists>i. Inl i \<in> Btv \<sigma> \<and> v = Inl (a i) \<and> w = Inl (g i)) \<or>
      (\<exists>\<rho>. Inr \<rho> \<in> Btv \<sigma> \<and> v = Inr (b \<rho>) \<and> w = Inr (k \<rho>))"
    if v: "v \<in> Ftv (smono ?A)" and w: "cl_name G H v = Some w" for v w
  proof -
    have "v \<notin> Ftv \<sigma>"
    proof
      assume vF: "v \<in> Ftv \<sigma>"
      show False
      proof (cases v)
        case (Inl \<beta>)
        with w have G: "G \<beta> \<noteq> None" by auto
        have "\<beta> \<in> range a"
        proof (rule ccontr)
          assume "\<beta> \<notin> range a"
          then have "G \<beta> = None" by (rule Gn)
          with G show False by simp
        qed
        then obtain i where "\<beta> = a i" by blast
        with Inl vF FY aY show False by blast
      next
        case (Inr \<rho>)
        with w have H: "H \<rho> \<noteq> None" by auto
        have "\<rho> \<in> range b"
        proof (rule ccontr)
          assume "\<rho> \<notin> range b"
          then have "H \<rho> = None" by (rule Hn)
          with H show False by simp
        qed
        then obtain \<rho>0 where "\<rho> = b \<rho>0" by blast
        with Inr vF FY bY show False by blast
      qed
    qed
    with fresh[OF v] consider (i) i where "Inl i \<in> Btv \<sigma>" "v = Inl (a i)"
      | (r) \<rho> where "Inr \<rho> \<in> Btv \<sigma>" "v = Inr (b \<rho>)"
      by blast
    then show ?thesis
    proof cases
      case i
      with w Ga have "w = Inl (g i)" by simp
      with i show ?thesis by blast
    next
      case r
      with w Hb have "w = Inr (k \<rho>)" by simp
      with r show ?thesis by blast
    qed
  qed
  show "v = v'" if v: "v \<in> Ftv (smono ?A)" and v': "v' \<in> Ftv (smono ?A)"
    and w: "cl_name G H v = Some w" and w': "cl_name G H v' = Some w" for v v' w
  proof (cases w)
    case (Inl j)
    from cl[OF v w] Inl obtain i where i: "Inl i \<in> Btv \<sigma>" "v = Inl (a i)" "j = g i" by auto
    from cl[OF v' w'] Inl obtain i' where i': "Inl i' \<in> Btv \<sigma>" "v' = Inl (a i')" "j = g i'" by auto
    from ig have "i = i'"
      by (rule inj_onD) (use i i' in simp_all)
    with i i' show ?thesis by simp
  next
    case (Inr \<rho>'')
    from cl[OF v w] Inr obtain \<rho> where r: "Inr \<rho> \<in> Btv \<sigma>" "v = Inr (b \<rho>)" "\<rho>'' = k \<rho>" by auto
    from cl[OF v' w'] Inr obtain \<rho>' where r': "Inr \<rho>' \<in> Btv \<sigma>" "v' = Inr (b \<rho>')" "\<rho>'' = k \<rho>'" by auto
    from ik have "\<rho> = \<rho>'"
      by (rule inj_onD) (use r r' in simp_all)
    with r r' show ?thesis by simp
  qed
  show "(\<exists>i. v = Inl (a i)) \<or> (\<exists>\<rho>. v = Inr (b \<rho>))"
    if v: "v \<in> Ftv (smono ?A)" and c: "cl_name G H v \<noteq> None" for v
  proof -
    obtain w where w: "cl_name G H v = Some w"
      using c by (cases "cl_name G H v") simp_all
    from cl[OF v w] show ?thesis by blast
  qed
  show "v \<in> Y \<or> (\<exists>i. v = Inl (a i)) \<or> (\<exists>\<rho>. v = Inr (b \<rho>))" if v: "v \<in> Ftv (smono ?A)" for v
    using fresh[OF v] FY by blast
  show "sclose_map G H (smono ?A) = srename g k \<sigma>"
  proof (rule sclose_map_sinst_rename)
    show "G \<beta> = None" if "Inl \<beta> \<in> Ftv \<sigma>" for \<beta>
    proof (rule Gn)
      show "\<beta> \<notin> range a" using that FY aY by blast
    qed
    show "H \<rho> = None" if "Inr \<rho> \<in> Ftv \<sigma>" for \<rho>
    proof (rule Hn)
      show "\<rho> \<notin> range b" using that FY bY by blast
    qed
  qed (simp_all add: Ga Hb)
qed

subsubsection \<open>Closing fresh variables again\<close>

text \<open>\<open>fresh_inst Y j\<close> instantiates the bound variables of a scheme by fresh variables outside the
  finite set \<open>Y\<close>: the index \<open>i\<close> by a type variable for \<open>(j, i)\<close> and the bound tail \<open>\<rho>\<close> by an
  environment type variable for \<open>(j, \<rho>)\<close> with the prohibited variables of \<open>\<rho>\<close>.  Closing these
  fresh variables again by rules TypeGen and EnvGen gives the scheme back, with its bound
  variables renamed by any injective renaming that keeps \<open>PVar\<close> (\<open>mltyping_close_fresh\<close>).  With
  rule TypeInst this renames the bound variables of a type (\<open>mltyping_srename\<close>), and it is the
  final generalization in the proof of Theorem 2 (\<open>mltyping_regen\<close>, note H15).\<close>

definition fresh_inst :: "(tvar + evar) set \<Rightarrow> nat \<Rightarrow> subst" where
  "fresh_inst Y j = (\<lambda>i. TVar (fresh_tvar {\<alpha>. Inl \<alpha> \<in> Y} (prod_encode (j, i))),
     \<lambda>\<rho>. Env fmempty (fresh_ev {\<rho>. Inr \<rho> \<in> Y} j \<rho>))"

lemma valid_inst_fresh_inst [simp]: "valid_inst (fresh_inst Y j)"
  by (simp add: valid_inst_def fresh_inst_def)

lemma mltyping_close_fresh:
  assumes M: "\<Gamma> \<turnstile> M : ug (smono (sinst (fresh_inst Y j) \<sigma>))"
    and finY: "finite Y" and FY: "Ftv \<sigma> \<union> Ftv_ep \<Gamma> \<subseteq> Y"
    and ig: "inj_on g {i. Inl i \<in> Btv \<sigma>}" and ik: "inj_on k {\<rho>. Inr \<rho> \<in> Btv \<sigma>}"
    and pk: "pvar_keep_fun k"
  shows "\<Gamma> \<turnstile> M : ug (srename g k \<sigma>)"
proof -
  define a where "a i = fresh_tvar {\<alpha>. Inl \<alpha> \<in> Y} (prod_encode (j, i))" for i
  define b where "b = fresh_ev {\<rho>. Inr \<rho> \<in> Y} j"
  have fi: "fresh_inst Y j = (\<lambda>i. TVar (a i), \<lambda>\<rho>. Env fmempty (b \<rho>))"
    by (simp add: fresh_inst_def a_def b_def)
  define G where "G \<beta> = (if \<beta> \<in> range a then Some (g (inv a \<beta>)) else None)" for \<beta>
  define H where "H \<rho>' = (if \<rho>' \<in> range b then Some (k (inv b \<rho>')) else None)" for \<rho>'
  have aY: "Inl (a i) \<notin> Y" for i
    using fresh_tvar_notin[of "{\<alpha>. Inl \<alpha> \<in> Y}"] finY by (simp add: a_def)
  have bY: "Inr (b \<rho>) \<notin> Y" for \<rho>
    using fresh_ev_notin[of "{\<rho>. Inr \<rho> \<in> Y}"] finY by (simp add: b_def)
  have inja: "inj a" by (rule injI) (simp add: a_def fresh_tvar_def)
  have injb: "inj b" by (rule injI) (simp add: b_def)
  have pb: "pvar (b \<rho>) = pvar \<rho>" for \<rho> by (simp add: b_def)
  have Ga: "G (a i) = Some (g i)" for i using inja by (simp add: G_def)
  have Gn: "\<And>\<beta>. \<beta> \<notin> range a \<Longrightarrow> G \<beta> = None" by (simp add: G_def)
  have Hb: "H (b \<rho>) = Some (k \<rho>)" for \<rho> using injb by (simp add: H_def)
  have Hn: "\<And>\<rho>. \<rho> \<notin> range b \<Longrightarrow> H \<rho> = None" by (simp add: H_def)
  have F\<sigma>: "Ftv \<sigma> \<subseteq> Y" using FY by blast
  let ?A = "sinst (\<lambda>i. TVar (a i), \<lambda>\<rho>. Env fmempty (b \<rho>)) \<sigma>"
  have fc: "pvar_keep H"
    "\<And>v v' w. v \<in> Ftv (smono ?A) \<Longrightarrow> v' \<in> Ftv (smono ?A) \<Longrightarrow> cl_name G H v = Some w \<Longrightarrow>
      cl_name G H v' = Some w \<Longrightarrow> v = v'"
    "\<And>v. v \<in> Ftv (smono ?A) \<Longrightarrow> cl_name G H v \<noteq> None \<Longrightarrow> (\<exists>i. v = Inl (a i)) \<or> (\<exists>\<rho>. v = Inr (b \<rho>))"
    "sclose_map G H (smono ?A) = srename g k \<sigma>"
    by (rule fresh_close(1,2,3,5)[OF pb aY bY F\<sigma> ig ik pk Ga Gn Hb Hn]; assumption)+
  have A: "\<Gamma> \<turnstile> M : ug (smono ?A)" using M fi by simp
  have "\<Gamma> \<turnstile> M : ug (sclose_map G H (smono ?A))"
  proof (rule mltyping_TypeGen_map[OF A])
    show "pvar_keep H" by (rule fc(1))
    show "v = v'" if "v \<in> Ftv (smono ?A)" "v' \<in> Ftv (smono ?A)" "cl_name G H v = Some w"
      "cl_name G H v' = Some w" for v v' w
      using that by (rule fc(2))
    show "v \<notin> Ftv_ep \<Gamma>" if "v \<in> Ftv (smono ?A)" "cl_name G H v \<noteq> None" for v
      using fc(3)[OF that] aY bY FY by auto
  qed simp
  then show ?thesis unfolding fc(4) .
qed

subsubsection \<open>Renaming the bound variables of a type\<close>

lemma mltyping_srename:
  assumes M: "\<Gamma> \<turnstile> M : ug \<sigma>" and ig: "inj_on g {i. Inl i \<in> Btv \<sigma>}"
    and ik: "inj_on k {\<rho>. Inr \<rho> \<in> Btv \<sigma>}" and pk: "pvar_keep_fun k"
  shows "\<Gamma> \<turnstile> M : ug (srename g k \<sigma>)"
proof -
  have A: "\<Gamma> \<turnstile> M : ug (smono (sinst (fresh_inst (Ftv \<sigma> \<union> Ftv_ep \<Gamma>) 0) \<sigma>))"
    using M valid_inst_fresh_inst by (rule mltyping_TypeInst_all)
  show ?thesis by (rule mltyping_close_fresh[OF A _ _ ig ik pk]) simp_all
qed

text \<open>The final generalization of the proof of Theorem 2 (note H15): a type of an instance with
  fresh variables gives the scheme itself.\<close>

lemma mltyping_regen:
  assumes "\<Gamma> \<turnstile> M : ug (smono (sinst (fresh_inst (Ftv \<sigma> \<union> Ftv_ep \<Gamma>) 0) \<sigma>))"
  shows "\<Gamma> \<turnstile> M : ug \<sigma>"
proof -
  have "\<Gamma> \<turnstile> M : ug (srename (\<lambda>i. i) (\<lambda>\<rho>. \<rho>) \<sigma>)"
    by (rule mltyping_close_fresh[OF assms]) (simp_all add: pvar_keep_fun_def)
  then show ?thesis by simp
qed

subsubsection \<open>Inverse renamings\<close>

text \<open>An inverse of a renaming \<open>f\<close> on \<open>A\<close> that is the identity outside \<open>f ` A\<close>, so that it keeps
  \<open>PVar\<close> if \<open>f\<close> does.\<close>

definition inv_ren :: "'a set \<Rightarrow> ('a \<Rightarrow> 'a) \<Rightarrow> 'a \<Rightarrow> 'a" where
  "inv_ren A f y = (if y \<in> f ` A then inv_into A f y else y)"

lemma inv_ren_f [simp]: "inj_on f A \<Longrightarrow> x \<in> A \<Longrightarrow> inv_ren A f (f x) = x"
  by (simp add: inv_ren_def)

lemma inj_on_inv_ren: "inj_on (inv_ren A f) (f ` A)"
proof (rule inj_onI)
  fix y y'
  assume y: "y \<in> f ` A" and y': "y' \<in> f ` A" and eq: "inv_ren A f y = inv_ren A f y'"
  then have "inv_into A f y = inv_into A f y'" by (simp add: inv_ren_def)
  then have "f (inv_into A f y) = f (inv_into A f y')" by simp
  with y y' show "y = y'" by (simp add: f_inv_into_f)
qed

lemma pvar_keep_fun_inv_ren: "pvar_keep_fun k \<Longrightarrow> pvar_keep_fun (inv_ren A k)"
  unfolding pvar_keep_fun_def
proof (intro allI)
  fix \<rho>
  assume pk: "\<forall>\<rho>. pvar (k \<rho>) = pvar \<rho>"
  show "pvar (inv_ren A k \<rho>) = pvar \<rho>"
  proof (cases "\<rho> \<in> k ` A")
    case True
    then have "k (inv_into A k \<rho>) = \<rho>" by (rule f_inv_into_f)
    then have "pvar \<rho> = pvar (inv_into A k \<rho>)" using pk by metis
    with True show ?thesis by (simp add: inv_ren_def)
  qed (simp add: inv_ren_def)
qed

lemma Inl_in_map_sum_image: "Inl i \<in> map_sum g k ` B \<longleftrightarrow> (\<exists>j. Inl j \<in> B \<and> i = g j)"
proof
  assume "Inl i \<in> map_sum g k ` B"
  then obtain u where "u \<in> B" "Inl i = map_sum g k u" by blast
  then show "\<exists>j. Inl j \<in> B \<and> i = g j" by (cases u) auto
next
  assume "\<exists>j. Inl j \<in> B \<and> i = g j"
  then obtain j where "Inl j \<in> B" "i = g j" by blast
  then show "Inl i \<in> map_sum g k ` B" by (auto intro: image_eqI[of _ _ "Inl j"])
qed

lemma Inr_in_map_sum_image: "Inr \<rho> \<in> map_sum g k ` B \<longleftrightarrow> (\<exists>\<rho>'. Inr \<rho>' \<in> B \<and> \<rho> = k \<rho>')"
proof
  assume "Inr \<rho> \<in> map_sum g k ` B"
  then obtain u where "u \<in> B" "Inr \<rho> = map_sum g k u" by blast
  then show "\<exists>\<rho>'. Inr \<rho>' \<in> B \<and> \<rho> = k \<rho>'" by (cases u) auto
next
  assume "\<exists>\<rho>'. Inr \<rho>' \<in> B \<and> \<rho> = k \<rho>'"
  then obtain \<rho>' where "Inr \<rho>' \<in> B" "\<rho> = k \<rho>'" by blast
  then show "Inr \<rho> \<in> map_sum g k ` B" by (auto intro: image_eqI[of _ _ "Inr \<rho>'"])
qed

lemma Inl_Btv_srename: "{i. Inl i \<in> Btv (srename g k \<sigma>)} = g ` {i. Inl i \<in> Btv \<sigma>}"
  and Inr_Btv_srename: "{\<rho>. Inr \<rho> \<in> Btv (srename g k \<sigma>)} = k ` {\<rho>. Inr \<rho> \<in> Btv \<sigma>}"
  by (auto simp: Inl_in_map_sum_image Inr_in_map_sum_image)

lemma srename_inv_ren:
  assumes "inj_on g {i. Inl i \<in> Btv \<sigma>}" and "inj_on k {\<rho>. Inr \<rho> \<in> Btv \<sigma>}"
  shows "srename (inv_ren {i. Inl i \<in> Btv \<sigma>} g) (inv_ren {\<rho>. Inr \<rho> \<in> Btv \<sigma>} k) (srename g k \<sigma>) = \<sigma>"
proof -
  have "srename (inv_ren {i. Inl i \<in> Btv \<sigma>} g) (inv_ren {\<rho>. Inr \<rho> \<in> Btv \<sigma>} k) (srename g k \<sigma>) =
      srename (inv_ren {i. Inl i \<in> Btv \<sigma>} g \<circ> g) (inv_ren {\<rho>. Inr \<rho> \<in> Btv \<sigma>} k \<circ> k) \<sigma>"
    by (rule srename_srename)
  also have "\<dots> = srename (\<lambda>i. i) (\<lambda>\<rho>. \<rho>) \<sigma>"
    by (rule srename_cong) (simp_all add: assms)
  finally show ?thesis by simp
qed

text \<open>The renaming back of a renamed type (for rule Var in \<open>mltyping_ctx_rename\<close>).\<close>

lemma mltyping_srename_back:
  assumes M: "\<Gamma> \<turnstile> M : ug (srename g k \<sigma>)" and ig: "inj_on g {i. Inl i \<in> Btv \<sigma>}"
    and ik: "inj_on k {\<rho>. Inr \<rho> \<in> Btv \<sigma>}" and pk: "pvar_keep_fun k"
  shows "\<Gamma> \<turnstile> M : ug \<sigma>"
proof -
  have "\<Gamma> \<turnstile> M : ug (srename (inv_ren {i. Inl i \<in> Btv \<sigma>} g) (inv_ren {\<rho>. Inr \<rho> \<in> Btv \<sigma>} k) (srename g k \<sigma>))"
  proof (rule mltyping_srename[OF M])
    show "inj_on (inv_ren {i. Inl i \<in> Btv \<sigma>} g) {i. Inl i \<in> Btv (srename g k \<sigma>)}"
      unfolding Inl_Btv_srename by (rule inj_on_inv_ren)
    show "inj_on (inv_ren {\<rho>. Inr \<rho> \<in> Btv \<sigma>} k) {\<rho>. Inr \<rho> \<in> Btv (srename g k \<sigma>)}"
      unfolding Inr_Btv_srename by (rule inj_on_inv_ren)
    show "pvar_keep_fun (inv_ren {\<rho>. Inr \<rho> \<in> Btv \<sigma>} k)"
      using pk by (rule pvar_keep_fun_inv_ren)
  qed
  then show ?thesis
    using ig ik by (simp add: srename_inv_ren)
qed

subsubsection \<open>Renaming the bound variables of the bindings\<close>

text \<open>\<open>ep_rename gs ks \<Gamma>\<close> renames the bound variables of the binding of \<open>x\<close> in \<open>\<Gamma>\<close> by \<open>gs x\<close> (the
  bound indices) and \<open>ks x\<close> (the bound tails); the tail of \<open>\<Gamma>\<close> is kept.  The renaming is
  admissible for \<open>\<Gamma>\<close> (\<open>ren_ok\<close>) if it is injective on the bound variables of each binding and
  keeps \<open>PVar\<close>.\<close>

definition ep_rename :: "(var \<Rightarrow> nat \<Rightarrow> nat) \<Rightarrow> (var \<Rightarrow> evar \<Rightarrow> evar) \<Rightarrow> envpoly \<Rightarrow> envpoly" where
  "ep_rename gs ks \<Gamma> = EP (fmmap_keys (\<lambda>x \<sigma>. srename (gs x) (ks x) \<sigma>) (epbinds \<Gamma>)) (eptl \<Gamma>)"

definition ren_ok :: "(var \<Rightarrow> nat \<Rightarrow> nat) \<Rightarrow> (var \<Rightarrow> evar \<Rightarrow> evar) \<Rightarrow> envpoly \<Rightarrow> bool" where
  "ren_ok gs ks \<Gamma> \<longleftrightarrow> (\<forall>x. pvar_keep_fun (ks x)) \<and>
     (\<forall>x \<sigma>. eplookup \<Gamma> x = Some \<sigma> \<longrightarrow> inj_on (gs x) {i. Inl i \<in> Btv \<sigma>} \<and> inj_on (ks x) {\<rho>. Inr \<rho> \<in> Btv \<sigma>})"

lemma ren_okD:
  assumes "ren_ok gs ks \<Gamma>"
  shows "pvar_keep_fun (ks x)"
    and "eplookup \<Gamma> x = Some \<sigma> \<Longrightarrow> inj_on (gs x) {i. Inl i \<in> Btv \<sigma>}"
    and "eplookup \<Gamma> x = Some \<sigma> \<Longrightarrow> inj_on (ks x) {\<rho>. Inr \<rho> \<in> Btv \<sigma>}"
  using assms by (simp_all add: ren_ok_def)

lemma ep_rename_EP: "ep_rename gs ks (EP m T) = EP (fmmap_keys (\<lambda>x \<sigma>. srename (gs x) (ks x) \<sigma>) m) T"
  by (simp add: ep_rename_def)

lemma epdom_ep_rename [simp]: "epdom (ep_rename gs ks \<Gamma>) = epdom \<Gamma>"
  and eptl_ep_rename [simp]: "eptl (ep_rename gs ks \<Gamma>) = eptl \<Gamma>"
  and eplookup_ep_rename: "eplookup (ep_rename gs ks \<Gamma>) x = map_option (srename (gs x) (ks x)) (eplookup \<Gamma> x)"
  by (cases \<Gamma>; simp add: ep_rename_def)+

lemma ep_rename_ext: "ep_rename gs ks (\<lblot>x : \<sigma>\<rblot> \<Gamma>) = \<lblot>x : srename (gs x) (ks x) \<sigma>\<rblot> (ep_rename gs ks \<Gamma>)"
  by (cases \<Gamma>) (simp add: ep_rename_def fmmap_keys_fmupd')

lemma Ftv_ep_rename [simp]: "Ftv_ep (ep_rename gs ks \<Gamma>) = Ftv_ep \<Gamma>"
proof (cases \<Gamma>)
  case (EP m T)
  have "v \<in> Ftv_ep (ep_rename gs ks \<Gamma>) \<longleftrightarrow> v \<in> Ftv_ep \<Gamma>" for v
  proof
    assume "v \<in> Ftv_ep (ep_rename gs ks \<Gamma>)"
    then have "v \<in> eptail_ftv T \<or> (\<exists>x s. fmlookup m x = Some s \<and> v \<in> Ftv s)"
      using EP by (auto simp: ep_rename_def fmlookup_ran'_iff)
    then show "v \<in> Ftv_ep \<Gamma>"
      using EP by (auto intro: fmran'I)
  next
    assume "v \<in> Ftv_ep \<Gamma>"
    then have "v \<in> eptail_ftv T \<or> (\<exists>x s. fmlookup m x = Some s \<and> v \<in> Ftv s)"
      using EP by (auto simp: fmlookup_ran'_iff)
    then show "v \<in> Ftv_ep (ep_rename gs ks \<Gamma>)"
    proof
      assume "v \<in> eptail_ftv T"
      then show ?thesis using EP by (simp add: ep_rename_def)
    next
      assume "\<exists>x s. fmlookup m x = Some s \<and> v \<in> Ftv s"
      then obtain x s where lk: "fmlookup m x = Some s" and vs: "v \<in> Ftv s" by blast
      let ?s = "srename (gs x) (ks x) s"
      have "fmlookup (fmmap_keys (\<lambda>x \<sigma>. srename (gs x) (ks x) \<sigma>) m) x = Some ?s"
        using lk by simp
      then have "?s \<in> fmran' (fmmap_keys (\<lambda>x \<sigma>. srename (gs x) (ks x) \<sigma>) m)"
        by (rule fmran'I)
      moreover have "v \<in> Ftv ?s" using vs by simp
      ultimately show ?thesis
        using EP unfolding ep_rename_def by (simp only: epbinds.simps eptl.simps Ftv_ep_EP) blast
    qed
  qed
  then show ?thesis by blast
qed

lemma valid_ep_rename: "(\<And>x. pvar_keep_fun (ks x)) \<Longrightarrow> valid_ep (ep_rename gs ks \<Gamma>) \<longleftrightarrow> valid_ep \<Gamma>"
  by (cases \<Gamma>) (auto simp: ep_rename_def valid_srename)

text \<open>The inverse of an admissible renaming of the bindings.\<close>

definition ep_rename_inv_g :: "(var \<Rightarrow> nat \<Rightarrow> nat) \<Rightarrow> envpoly \<Rightarrow> var \<Rightarrow> nat \<Rightarrow> nat" where
  "ep_rename_inv_g gs \<Gamma> x = inv_ren {i. Inl i \<in> Btv (the (eplookup \<Gamma> x))} (gs x)"

definition ep_rename_inv_k :: "(var \<Rightarrow> evar \<Rightarrow> evar) \<Rightarrow> envpoly \<Rightarrow> var \<Rightarrow> evar \<Rightarrow> evar" where
  "ep_rename_inv_k ks \<Gamma> x = inv_ren {\<rho>. Inr \<rho> \<in> Btv (the (eplookup \<Gamma> x))} (ks x)"

lemma ren_ok_inv:
  assumes "ren_ok gs ks \<Gamma>"
  shows "ren_ok (ep_rename_inv_g gs \<Gamma>) (ep_rename_inv_k ks \<Gamma>) (ep_rename gs ks \<Gamma>)"
  unfolding ren_ok_def
proof (intro conjI allI impI)
  fix x
  show "pvar_keep_fun (ep_rename_inv_k ks \<Gamma> x)"
    unfolding ep_rename_inv_k_def using ren_okD(1)[OF assms] by (rule pvar_keep_fun_inv_ren)
next
  fix x \<sigma>'
  assume "eplookup (ep_rename gs ks \<Gamma>) x = Some \<sigma>'"
  then obtain \<sigma> where \<sigma>: "eplookup \<Gamma> x = Some \<sigma>" and \<sigma>': "\<sigma>' = srename (gs x) (ks x) \<sigma>"
    by (auto simp: eplookup_ep_rename)
  show "inj_on (ep_rename_inv_g gs \<Gamma> x) {i. Inl i \<in> Btv \<sigma>'}"
    unfolding ep_rename_inv_g_def \<sigma> \<sigma>' option.sel Inl_Btv_srename by (rule inj_on_inv_ren)
  show "inj_on (ep_rename_inv_k ks \<Gamma> x) {\<rho>. Inr \<rho> \<in> Btv \<sigma>'}"
    unfolding ep_rename_inv_k_def \<sigma> \<sigma>' option.sel Inr_Btv_srename by (rule inj_on_inv_ren)
qed

lemma ep_rename_inv:
  assumes "ren_ok gs ks \<Gamma>"
  shows "ep_rename (ep_rename_inv_g gs \<Gamma>) (ep_rename_inv_k ks \<Gamma>) (ep_rename gs ks \<Gamma>) = \<Gamma>"
proof (rule ep_eqI)
  fix x
  show "eplookup (ep_rename (ep_rename_inv_g gs \<Gamma>) (ep_rename_inv_k ks \<Gamma>) (ep_rename gs ks \<Gamma>)) x = eplookup \<Gamma> x"
  proof (cases "eplookup \<Gamma> x")
    case (Some \<sigma>)
    have "srename (ep_rename_inv_g gs \<Gamma> x) (ep_rename_inv_k ks \<Gamma> x) (srename (gs x) (ks x) \<sigma>) = \<sigma>"
      unfolding ep_rename_inv_g_def ep_rename_inv_k_def Some option.sel
      by (rule srename_inv_ren) (use ren_okD(2,3)[OF assms Some] in simp_all)
    with Some show ?thesis by (simp add: eplookup_ep_rename)
  qed (simp add: eplookup_ep_rename)
qed simp

subsubsection \<open>Renaming the bound variables of the bindings of the type\<close>

text \<open>The fresh variables of the binding of \<open>x\<close> are those for \<open>j x\<close>, for an injective \<open>j\<close>, so the
  bindings have different fresh variables; the tail must not be one of them.\<close>

lemma fmmap_fmmap_keys: "fmmap g (fmmap_keys f m) = fmmap_keys (\<lambda>x v. g (f x v)) m"
  by (rule fmap_ext) (simp add: option.map_comp o_def)

lemma mltyping_close_fresh_all:
  assumes M: "\<Gamma> \<turnstile> M : UEnv (EP (fmmap_keys (\<lambda>x \<sigma>. smono (sinst (fresh_inst Y (j x)) \<sigma>)) m) T)"
    and finY: "finite Y" and FY: "Ftv_ep \<Gamma> \<subseteq> Y"
    and mY: "\<And>x \<sigma>. fmlookup m x = Some \<sigma> \<Longrightarrow> Ftv \<sigma> \<subseteq> Y" and inj: "inj j"
    and TY: "\<And>x \<rho>. Inr (fresh_ev {\<rho>. Inr \<rho> \<in> Y} (j x) \<rho>) \<notin> eptail_ftv T"
    and ok: "ren_ok gs ks (EP m T)"
  shows "\<Gamma> \<turnstile> M : UEnv (EP (fmmap_keys (\<lambda>x \<sigma>. srename (gs x) (ks x) \<sigma>) m) T)"
proof -
  define a where "a x i = fresh_tvar {\<alpha>. Inl \<alpha> \<in> Y} (prod_encode (j x, i))" for x i
  define b where "b x = fresh_ev {\<rho>. Inr \<rho> \<in> Y} (j x)" for x
  have fi: "fresh_inst Y (j x) = (\<lambda>i. TVar (a x i), \<lambda>\<rho>. Env fmempty (b x \<rho>))" for x
    by (simp add: fresh_inst_def a_def b_def)
  define G where "G x \<beta> = (if \<beta> \<in> range (a x) then Some (gs x (inv (a x) \<beta>)) else None)" for x \<beta>
  define H where "H x \<rho>' = (if \<rho>' \<in> range (b x) then Some (ks x (inv (b x) \<rho>')) else None)" for x \<rho>'
  have aY: "Inl (a x i) \<notin> Y" for x i
    using fresh_tvar_notin[of "{\<alpha>. Inl \<alpha> \<in> Y}"] finY by (simp add: a_def)
  have bY: "Inr (b x \<rho>) \<notin> Y" for x \<rho>
    using fresh_ev_notin[of "{\<rho>. Inr \<rho> \<in> Y}"] finY by (simp add: b_def)
  have a_inj: "a x i = a y l \<longleftrightarrow> x = y \<and> i = l" for x y i l
  proof
    assume "a x i = a y l"
    then have "prod_encode (j x, i) = prod_encode (j y, l)"
      using inj_fresh_tvar[of "{\<alpha>. Inl \<alpha> \<in> Y}"] by (simp add: a_def inj_eq)
    then show "x = y \<and> i = l" using inj by (simp add: inj_eq)
  qed simp
  have b_inj: "b x \<rho> = b y \<rho>' \<longleftrightarrow> x = y \<and> \<rho> = \<rho>'" for x y \<rho> \<rho>'
    using inj by (auto simp: b_def inj_eq)
  have inja: "inj (a x)" for x by (rule injI) (simp add: a_inj)
  have injb: "inj (b x)" for x by (rule injI) (simp add: b_inj)
  have pb: "pvar (b x \<rho>) = pvar \<rho>" for x \<rho> by (simp add: b_def)
  have Ga: "G x (a x i) = Some (gs x i)" for x i using inja by (simp add: G_def)
  have Gn: "G x \<beta> = None" if "\<beta> \<notin> range (a x)" for x \<beta> using that by (simp add: G_def)
  have Hb: "H x (b x \<rho>) = Some (ks x \<rho>)" for x \<rho> using injb by (simp add: H_def)
  have Hn: "H x \<rho> = None" if "\<rho> \<notin> range (b x)" for x \<rho> using that by (simp add: H_def)
  have lk: "eplookup (EP m T) x = Some \<sigma>" if "fmlookup m x = Some \<sigma>" for x \<sigma>
    using that by simp
  have pk: "pvar_keep_fun (ks x)" for x using ren_okD(1)[OF ok] .
  have ig: "inj_on (gs x) {i. Inl i \<in> Btv \<sigma>}" if "fmlookup m x = Some \<sigma>" for x \<sigma>
    using ren_okD(2)[OF ok lk[OF that]] .
  have ik: "inj_on (ks x) {\<rho>. Inr \<rho> \<in> Btv \<sigma>}" if "fmlookup m x = Some \<sigma>" for x \<sigma>
    using ren_okD(3)[OF ok lk[OF that]] .
  have fc: "\<And>v v' w. v \<in> Ftv (smono (sinst (fresh_inst Y (j x)) \<sigma>)) \<Longrightarrow>
      v' \<in> Ftv (smono (sinst (fresh_inst Y (j x)) \<sigma>)) \<Longrightarrow>
      cl_name (G x) (H x) v = Some w \<Longrightarrow> cl_name (G x) (H x) v' = Some w \<Longrightarrow> v = v'"
    "\<And>v. v \<in> Ftv (smono (sinst (fresh_inst Y (j x)) \<sigma>)) \<Longrightarrow> cl_name (G x) (H x) v \<noteq> None \<Longrightarrow>
      (\<exists>i. v = Inl (a x i)) \<or> (\<exists>\<rho>. v = Inr (b x \<rho>))"
    "\<And>v. v \<in> Ftv (smono (sinst (fresh_inst Y (j x)) \<sigma>)) \<Longrightarrow>
      v \<in> Y \<or> (\<exists>i. v = Inl (a x i)) \<or> (\<exists>\<rho>. v = Inr (b x \<rho>))"
    "sclose_map (G x) (H x) (smono (sinst (fresh_inst Y (j x)) \<sigma>)) = srename (gs x) (ks x) \<sigma>"
    if "fmlookup m x = Some \<sigma>" for x \<sigma>
    unfolding fi
    by (rule fresh_close(2-5)[of "b x" "a x" Y \<sigma> "gs x" "ks x" "G x" "H x",
          OF pb aY bY mY[OF that] ig[OF that] ik[OF that] pk Ga Gn Hb Hn]; assumption)+
  let ?m = "fmmap_keys (\<lambda>x \<sigma>. smono (sinst (fresh_inst Y (j x)) \<sigma>)) m"
  have step2: "\<Gamma> \<turnstile> M : UEnv (EP (fmmap_keys (\<lambda>x \<sigma>. sclose_map (G x) (H x) \<sigma>) ?m) T)"
    using M
  proof (rule mltyping_EnvGen_all)
    show "pvar_keep (H x)" for x
      unfolding pvar_keep_def
    proof (intro allI impI)
      fix \<rho>' \<rho>''
      assume h: "H x \<rho>' = Some \<rho>''"
      have "\<rho>' \<in> range (b x)"
      proof (rule ccontr)
        assume "\<rho>' \<notin> range (b x)"
        then have "H x \<rho>' = None" by (rule Hn)
        with h show False by simp
      qed
      then obtain \<rho> where \<rho>: "\<rho>' = b x \<rho>" by blast
      with h Hb have "\<rho>'' = ks x \<rho>" by simp
      with \<rho> pk pb show "pvar \<rho>'' = pvar \<rho>'" by (simp add: pvar_keep_fun_def)
    qed
  next
    fix x A v v' w
    assume A: "fmlookup ?m x = Some A" and vs: "v \<in> Ftv A" "v' \<in> Ftv A"
      "cl_name (G x) (H x) v = Some w" "cl_name (G x) (H x) v' = Some w"
    from A obtain \<sigma> where \<sigma>: "fmlookup m x = Some \<sigma>" and A': "A = smono (sinst (fresh_inst Y (j x)) \<sigma>)"
      by auto
    show "v = v'" using vs unfolding A' by (rule fc(1)[OF \<sigma>])
  next
    fix x A v
    assume A: "fmlookup ?m x = Some A" and v: "v \<in> Ftv A" and cv: "cl_name (G x) (H x) v \<noteq> None"
    from A obtain \<sigma> where \<sigma>: "fmlookup m x = Some \<sigma>" and A': "A = smono (sinst (fresh_inst Y (j x)) \<sigma>)"
      by auto
    have fresh: "(\<exists>i. v = Inl (a x i)) \<or> (\<exists>\<rho>. v = Inr (b x \<rho>))"
      using v cv unfolding A' by (rule fc(2)[OF \<sigma>])
    have notY: "v \<notin> Y" using fresh aY bY by auto
    have other: "v \<notin> Ftv \<tau>" if yx: "y \<noteq> x" and yl: "fmlookup ?m y = Some \<tau>" for y \<tau>
    proof
      assume v\<tau>: "v \<in> Ftv \<tau>"
      from yl obtain \<tau>0 where \<tau>0: "fmlookup m y = Some \<tau>0" and \<tau>: "\<tau> = smono (sinst (fresh_inst Y (j y)) \<tau>0)"
        by auto
      have "v \<in> Y \<or> (\<exists>i. v = Inl (a y i)) \<or> (\<exists>\<rho>. v = Inr (b y \<rho>))"
        using v\<tau> unfolding \<tau> by (rule fc(3)[OF \<tau>0])
      with fresh notY yx show False by (auto simp: a_inj b_inj)
    qed
    have "v \<notin> eptail_ftv T"
    proof
      assume vT: "v \<in> eptail_ftv T"
      then obtain \<rho>0 where "v = Inr \<rho>0" by (cases T) auto
      with fresh obtain \<rho> where "v = Inr (b x \<rho>)" by auto
      with vT TY[of x \<rho>] show False by (simp add: b_def)
    qed
    moreover have "v \<notin> Ftv_ep \<Gamma>" using notY FY by blast
    ultimately show "v \<notin> Ftv_ep \<Gamma> \<union> eptail_ftv T \<and> (\<forall>y \<tau>. y \<noteq> x \<longrightarrow> fmlookup ?m y = Some \<tau> \<longrightarrow> v \<notin> Ftv \<tau>)"
      using other by blast
  next
    fix x A v w
    assume "fmlookup ?m x = Some A" "v \<in> Ftv A" "cl_name (G x) (H x) v = Some w"
    then show "w \<notin> Btv A" by auto
  qed
  moreover have "fmmap_keys (\<lambda>x \<sigma>. sclose_map (G x) (H x) \<sigma>) ?m = fmmap_keys (\<lambda>x \<sigma>. srename (gs x) (ks x) \<sigma>) m"
  proof (rule fmap_ext)
    fix x
    show "fmlookup (fmmap_keys (\<lambda>x \<sigma>. sclose_map (G x) (H x) \<sigma>) ?m) x =
        fmlookup (fmmap_keys (\<lambda>x \<sigma>. srename (gs x) (ks x) \<sigma>) m) x"
    proof (cases "fmlookup m x")
      case (Some \<sigma>)
      have "sclose_map (G x) (H x) (smono (sinst (fresh_inst Y (j x)) \<sigma>)) = srename (gs x) (ks x) \<sigma>"
        by (rule fc(4)[OF Some])
      with Some show ?thesis by simp
    qed simp
  qed
  ultimately show ?thesis by simp
qed

lemma mltyping_ep_rename_ty:
  assumes M: "\<Gamma> \<turnstile> M : UEnv \<Gamma>'" and ok: "ren_ok gs ks \<Gamma>'"
  shows "\<Gamma> \<turnstile> M : UEnv (ep_rename gs ks \<Gamma>')"
proof (cases \<Gamma>')
  case (EP m T)
  let ?Y = "Ftv_ep \<Gamma> \<union> Ftv_ep \<Gamma>'"
  have finY: "finite ?Y" by simp
  have step1: "\<Gamma> \<turnstile> M : UEnv (EP (fmmap_keys (\<lambda>x \<sigma>. smono (sinst (fresh_inst ?Y x) \<sigma>)) m) T)"
  proof (rule mltyping_EnvInst_all)
    show "\<Gamma> \<turnstile> M : UEnv (EP m T)" using M EP by simp
  qed simp
  have "\<Gamma> \<turnstile> M : UEnv (EP (fmmap_keys (\<lambda>x \<sigma>. srename (gs x) (ks x) \<sigma>) m) T)"
  proof (rule mltyping_close_fresh_all[OF step1 finY])
    show "Ftv_ep \<Gamma> \<subseteq> ?Y" by simp
    show "Ftv \<sigma> \<subseteq> ?Y" if "fmlookup m x = Some \<sigma>" for x \<sigma>
      using that EP Ftv_ep_lookup[of \<Gamma>' x \<sigma>] by auto
    show "inj (\<lambda>x. x)" by simp
    show "Inr (fresh_ev {\<rho>. Inr \<rho> \<in> ?Y} x \<rho>) \<notin> eptail_ftv T" for x \<rho>
    proof
      assume "Inr (fresh_ev {\<rho>. Inr \<rho> \<in> ?Y} x \<rho>) \<in> eptail_ftv T"
      then have "Inr (fresh_ev {\<rho>. Inr \<rho> \<in> ?Y} x \<rho>) \<in> ?Y" using EP by auto
      moreover have "fresh_ev {\<rho>. Inr \<rho> \<in> ?Y} x \<rho> \<notin> {\<rho>. Inr \<rho> \<in> ?Y}"
        by (rule fresh_ev_notin) (simp add: finY)
      ultimately show False by simp
    qed
    show "ren_ok gs ks (EP m T)" using ok EP by simp
  qed
  then show ?thesis using EP by (simp add: ep_rename_EP)
qed

text \<open>The final generalization of the proof of Theorem 2 for an environment polytype (note
  H15): its instance with fresh variables for the bound variables of the bindings (those for
  \<open>Suc x\<close> in the binding of \<open>x\<close>) and, for a quantified tail \<open>\<forall>\<rho>\<close>, a fresh tail with the
  prohibited variables of \<open>\<rho>\<close> (the one for \<open>0\<close>).  Rules EnvGen and TailGen give the environment
  polytype back.\<close>

definition fresh_env_inst :: "(tvar + evar) set \<Rightarrow> envpoly \<Rightarrow> envty" where
  "fresh_env_inst Y \<Gamma> = Env (fmmap_keys (\<lambda>x \<sigma>. sinst (fresh_inst Y (Suc x)) \<sigma>) (epbinds \<Gamma>))
     (case eptl \<Gamma> of PFree \<rho> \<Rightarrow> \<rho> | PAll X \<Rightarrow> fresh_ev {\<rho>. Inr \<rho> \<in> Y} 0 (EVar X 0))"

lemma mltyping_regen_env:
  assumes M: "\<Gamma>0 \<turnstile> M : UEnv (ep_mono (fresh_env_inst (Ftv_ep \<Gamma>0 \<union> Ftv_ep \<Gamma>) \<Gamma>))"
  shows "\<Gamma>0 \<turnstile> M : UEnv \<Gamma>"
proof -
  obtain m T where \<Gamma>: "\<Gamma> = EP m T" by (cases \<Gamma>)
  define Y where "Y = Ftv_ep \<Gamma>0 \<union> Ftv_ep \<Gamma>"
  have M': "\<Gamma>0 \<turnstile> M : UEnv (ep_mono (fresh_env_inst Y \<Gamma>))" using M by (simp only: Y_def)
  have finY: "finite Y" by (simp add: Y_def)
  let ?\<rho>f = "case T of PFree \<rho> \<Rightarrow> \<rho> | PAll X \<Rightarrow> fresh_ev {\<rho>. Inr \<rho> \<in> Y} 0 (EVar X 0)"
  have em: "ep_mono (fresh_env_inst Y \<Gamma>) =
      EP (fmmap_keys (\<lambda>x \<sigma>. smono (sinst (fresh_inst Y (Suc x)) \<sigma>)) m) (PFree ?\<rho>f)"
    using \<Gamma> by (simp add: fresh_env_inst_def fmmap_fmmap_keys)
  have mY: "Ftv \<sigma> \<subseteq> Y" if "fmlookup m x = Some \<sigma>" for x \<sigma>
    using that \<Gamma> Ftv_ep_lookup[of \<Gamma> x \<sigma>] by (auto simp: Y_def)
  have step: "\<Gamma>0 \<turnstile> M : UEnv (EP (fmmap_keys (\<lambda>x \<sigma>. srename (\<lambda>i. i) (\<lambda>\<rho>. \<rho>) \<sigma>) m) (PFree ?\<rho>f))"
  proof (rule mltyping_close_fresh_all[OF _ finY])
    show "\<Gamma>0 \<turnstile> M : UEnv (EP (fmmap_keys (\<lambda>x \<sigma>. smono (sinst (fresh_inst Y (Suc x)) \<sigma>)) m) (PFree ?\<rho>f))"
      using M' em by simp
    show "Ftv_ep \<Gamma>0 \<subseteq> Y" by (simp add: Y_def)
    show "Ftv \<sigma> \<subseteq> Y" if "fmlookup m x = Some \<sigma>" for x \<sigma> using that by (rule mY)
    show "inj Suc" by simp
    show "Inr (fresh_ev {\<rho>. Inr \<rho> \<in> Y} (Suc x) \<rho>) \<notin> eptail_ftv (PFree ?\<rho>f)" for x \<rho>
    proof (cases T)
      case (PFree \<rho>0)
      have "Inr \<rho>0 \<in> Y" using \<Gamma> PFree by (simp add: Y_def)
      moreover have "fresh_ev {\<rho>. Inr \<rho> \<in> Y} (Suc x) \<rho> \<notin> {\<rho>. Inr \<rho> \<in> Y}"
        by (rule fresh_ev_notin) (simp add: finY)
      ultimately show ?thesis using PFree by auto
    next
      case (PAll X)
      then show ?thesis by simp
    qed
    show "ren_ok (\<lambda>_ i. i) (\<lambda>_ \<rho>. \<rho>) (EP m (PFree ?\<rho>f))"
      by (simp add: ren_ok_def pvar_keep_fun_def)
  qed
  have m_eq: "fmmap_keys (\<lambda>x \<sigma>. srename (\<lambda>i. i) (\<lambda>\<rho>. \<rho>) \<sigma>) m = m"
    by (rule fmap_ext) (simp add: option.map_ident)
  show ?thesis
  proof (cases T)
    case (PFree \<rho>)
    then show ?thesis using step m_eq \<Gamma> by simp
  next
    case (PAll X)
    let ?\<rho> = "fresh_ev {\<rho>. Inr \<rho> \<in> Y} 0 (EVar X 0)"
    have "\<Gamma>0 \<turnstile> M : UEnv (EP m (PFree ?\<rho>))" using step m_eq PAll by simp
    moreover have "Inr ?\<rho> \<notin> Ftv_ep \<Gamma>0 \<union> (\<Union>s \<in> fmran' m. Ftv s)"
    proof -
      have "?\<rho> \<notin> {\<rho>. Inr \<rho> \<in> Y}" by (rule fresh_ev_notin) (simp add: finY)
      moreover have "Ftv_ep \<Gamma>0 \<union> (\<Union>s \<in> fmran' m. Ftv s) \<subseteq> Y" using \<Gamma> by (auto simp: Y_def)
      ultimately show ?thesis by blast
    qed
    ultimately have "\<Gamma>0 \<turnstile> M : UEnv (EP m (PAll (pvar ?\<rho>)))" by (rule mltyping.TailGen)
    then show ?thesis using PAll \<Gamma> by simp
  qed
qed

subsubsection \<open>Renaming the bound variables of the bindings of the context\<close>

theorem mltyping_ctx_rename:
  assumes "\<Gamma> \<turnstile> M : \<E>" and "ren_ok gs ks \<Gamma>"
  shows "ep_rename gs ks \<Gamma> \<turnstile> M : \<E>"
  using assms
proof (induction arbitrary: gs ks rule: mltyping.induct)
  case (Var x \<Gamma> \<sigma>)
  have pk: "\<And>y. pvar_keep_fun (ks y)" using ren_okD(1)[OF Var.prems] .
  have lk: "eplookup (\<lblot>x : \<sigma>\<rblot> \<Gamma>) x = Some \<sigma>" by simp
  have ig: "inj_on (gs x) {i. Inl i \<in> Btv \<sigma>}" and ik: "inj_on (ks x) {\<rho>. Inr \<rho> \<in> Btv \<sigma>}"
    using ren_okD(2,3)[OF Var.prems lk] by simp_all
  have "\<lblot>x : srename (gs x) (ks x) \<sigma>\<rblot> ep_rename gs ks \<Gamma> \<turnstile> Var x : ug (srename (gs x) (ks x) \<sigma>)"
  proof (rule mltyping.Var)
    show "x |\<notin>| epdom (ep_rename gs ks \<Gamma>)" using Var.hyps(1) by simp
    have "valid_ep (ep_rename gs ks (\<lblot>x : \<sigma>\<rblot> \<Gamma>))" using Var.hyps(2) pk by (simp add: valid_ep_rename)
    then show "valid_ep (\<lblot>x : srename (gs x) (ks x) \<sigma>\<rblot> ep_rename gs ks \<Gamma>)" by (simp add: ep_rename_ext)
  qed
  then have "\<lblot>x : srename (gs x) (ks x) \<sigma>\<rblot> ep_rename gs ks \<Gamma> \<turnstile> Var x : ug \<sigma>"
    using ig ik pk by (rule mltyping_srename_back)
  then show ?case by (simp add: ep_rename_ext)
next
  case (Lam x A \<Gamma> M B \<sigma>)
  have pk: "\<And>y. pvar_keep_fun (ks y)" using ren_okD(1)[OF Lam.prems] .
  have "ren_ok gs ks (\<lblot>x : smono A\<rblot> \<Gamma>)"
    using Lam.prems by (auto simp: ren_ok_def split: if_splits)
  then have "ep_rename gs ks (\<lblot>x : smono A\<rblot> \<Gamma>) \<turnstile> M : ug (smono B)"
    by (rule Lam.IH)
  then have "\<lblot>x : smono A\<rblot> ep_rename gs ks \<Gamma> \<turnstile> M : ug (smono B)"
    by (simp add: ep_rename_ext)
  then have "\<lblot>x : srename (gs x) (ks x) \<sigma>\<rblot> ep_rename gs ks \<Gamma> \<turnstile> Lam x M : ug (smono (A \<rightarrow> B))"
    by (rule mltyping.Lam) (use Lam.hyps pk in \<open>simp_all add: valid_srename\<close>)
  then show ?case by (simp add: ep_rename_ext)
next
  case (App \<Gamma> M A B N)
  have "ep_rename gs ks \<Gamma> \<turnstile> M : ug (smono (A \<rightarrow> B))" and "ep_rename gs ks \<Gamma> \<turnstile> N : ug (smono A)"
    using App.IH App.prems by blast+
  then show ?case by (rule mltyping.App)
next
  case (Id \<Gamma>)
  have pk: "\<And>y. pvar_keep_fun (ks y)" using ren_okD(1)[OF Id.prems] .
  have "ep_rename gs ks \<Gamma> \<turnstile> Id : UEnv (ep_rename gs ks \<Gamma>)"
    using Id.hyps pk by (intro mltyping.Id) (simp add: valid_ep_rename)
  then have "ep_rename gs ks \<Gamma> \<turnstile> Id :
      UEnv (ep_rename (ep_rename_inv_g gs \<Gamma>) (ep_rename_inv_k ks \<Gamma>) (ep_rename gs ks \<Gamma>))"
    by (rule mltyping_ep_rename_ty) (rule ren_ok_inv[OF Id.prems])
  then show ?case
    using Id.prems by (simp add: ep_rename_inv)
next
  case (Extn \<Gamma> M \<sigma> N x \<tau> \<Gamma>')
  have "ep_rename gs ks \<Gamma> \<turnstile> M : ug \<sigma>" and "ep_rename gs ks \<Gamma> \<turnstile> N : UEnv (\<lblot>x : \<tau>\<rblot> \<Gamma>')"
    using Extn.IH Extn.prems by blast+
  then show ?case using Extn.hyps(3) by (rule mltyping.Extn)
next
  case (Comp \<Gamma> N \<Gamma>' M \<E>)
  have "ep_rename gs ks \<Gamma> \<turnstile> N : UEnv \<Gamma>'"
    using Comp.IH(1) Comp.prems by blast
  then show ?case using Comp.hyps(2) by (rule mltyping.Comp)
next
  case (TypeGen \<Gamma> M \<sigma> v w)
  then show ?case by (auto intro: mltyping.TypeGen)
next
  case (TypeInst \<Gamma> M \<sigma> \<phi> w)
  then show ?case by (auto intro: mltyping.TypeInst)
next
  case (EnvGen \<Gamma> M x \<sigma> \<Gamma>' v w)
  then show ?case by (auto intro: mltyping.EnvGen)
next
  case (EnvInst \<Gamma> M x \<sigma> \<Gamma>' \<phi> w)
  then show ?case by (auto intro: mltyping.EnvInst)
next
  case (TailGen \<Gamma> M m \<rho>)
  then show ?case by (auto intro: mltyping.TailGen)
next
  case (TailInst \<Gamma> M m X E)
  then show ?case by (auto intro: mltyping.TailInst)
next
  case (VarT m X y)
  have pk: "\<And>x. pvar_keep_fun (ks x)" using ren_okD(1)[OF VarT.prems] .
  have "EP (fmmap_keys (\<lambda>x \<sigma>. srename (gs x) (ks x) \<sigma>) m) (PAll X) \<turnstile> Var y : ug (SBnd 0)"
  proof (rule mltyping.VarT)
    have "valid_ep (ep_rename gs ks (EP m (PAll X)))" using VarT.hyps(1) pk by (simp add: valid_ep_rename)
    then show "valid_ep (EP (fmmap_keys (\<lambda>x \<sigma>. srename (gs x) (ks x) \<sigma>) m) (PAll X))" by (simp add: ep_rename_EP)
  qed (use VarT.hyps in simp_all)
  then show ?case by (simp add: ep_rename_EP)
next
  case (LamT x A m X M B)
  have "ren_ok gs ks (\<lblot>x : smono A\<rblot> (EP m (PAll (finsert x X))))"
    using LamT.prems by (auto simp: ren_ok_def split: if_splits)
  then have "ep_rename gs ks (\<lblot>x : smono A\<rblot> (EP m (PAll (finsert x X)))) \<turnstile> M : ug (smono B)"
    by (rule LamT.IH)
  then have "\<lblot>x : smono A\<rblot> (EP (fmmap_keys (\<lambda>x \<sigma>. srename (gs x) (ks x) \<sigma>) m) (PAll (finsert x X))) \<turnstile>
      M : ug (smono B)"
    by (simp add: ep_rename_EP fmmap_keys_fmupd')
  then have "EP (fmmap_keys (\<lambda>x \<sigma>. srename (gs x) (ks x) \<sigma>) m) (PAll X) \<turnstile> Lam x M : ug (smono (A \<rightarrow> B))"
    by (rule mltyping.LamT) (use LamT.hyps in simp_all)
  then show ?case by (simp add: ep_rename_EP)
qed

corollary mltyping_ctx_rename_iff:
  assumes "ren_ok gs ks \<Gamma>"
  shows "ep_rename gs ks \<Gamma> \<turnstile> M : \<E> \<longleftrightarrow> \<Gamma> \<turnstile> M : \<E>"
proof
  assume "ep_rename gs ks \<Gamma> \<turnstile> M : \<E>"
  then have "ep_rename (ep_rename_inv_g gs \<Gamma>) (ep_rename_inv_k ks \<Gamma>) (ep_rename gs ks \<Gamma>) \<turnstile> M : \<E>"
    by (rule mltyping_ctx_rename) (rule ren_ok_inv[OF assms])
  then show "\<Gamma> \<turnstile> M : \<E>"
    using assms by (simp add: ep_rename_inv)
next
  assume "\<Gamma> \<turnstile> M : \<E>"
  then show "ep_rename gs ks \<Gamma> \<turnstile> M : \<E>"
    using assms by (rule mltyping_ctx_rename)
qed

end
