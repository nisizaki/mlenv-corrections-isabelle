theory P1_Generic_Instance
  imports P1_ML_Typing
begin

section \<open>Outermost-quantified environment types and the generic instance relation (Section 4.1)\<close>

text \<open>
  Definitions 17 and 18 and Lemmas 1 and 2 of \<^verbatim>\<open>md/4-1-revised.md\<close> (note G20).

  An outermost-quantified environment type \<open>\<forall>\<alpha>\<^sub>1\<dots>\<forall>\<alpha>\<^sub>n.E\<close> (Definition 17) is an environment
  scheme \<open>SE m \<rho>\<close>: its bound indices are quantified at the outside and shared by all
  bindings.  (In an environment polytype \<open>EP m \<rho>\<close> each binding has its own quantifiers.)

  The generic instance relation \<open>\<preceq>\<close> (Definition 18, as revised by note G20) is defined by the
  sets of well-formed monotype instances: \<open>\<A> \<preceq> \<B>\<close> iff every instance of \<open>\<B>\<close> is an instance
  of \<open>\<A>\<close>.  An environment monotype has the instances \<open>{E}\<close> both as a general polytype and as
  an environment polytype (\<open>uinsts_ucanon\<close>).
\<close>

subsection \<open>Definition 17: outermost-quantified environment types\<close>

text \<open>\<open>sforall_env \<alpha>s E\<close> is \<open>\<forall>\<alpha>\<^sub>1\<dots>\<forall>\<alpha>\<^sub>n.E\<close> for the list \<open>\<alpha>s = [\<alpha>\<^sub>1, \<dots>, \<alpha>\<^sub>n]\<close>, as \<open>sforall\<close> for
  general polytypes.\<close>

definition sforall_env :: "tvar list \<Rightarrow> envty \<Rightarrow> senv" where
  "sforall_env \<alpha>s E = sclose_map_env (list_index \<alpha>s) (smono_env E)"

lemma sforall_SEnv: "sforall \<alpha>s (TEnv E) = SEnv (sforall_env \<alpha>s E)"
  by (simp add: sforall_def sforall_env_def)

lemmas Definition_17 = sforall_env_def

subsection \<open>Definition 18: instances and the generic instance relation\<close>

definition sinsts_env :: "senv \<Rightarrow> envty set" where
  "sinsts_env e = {sinst_env f e |f. \<forall>i. valid_ty (f i)}"

definition epinsts :: "envpoly \<Rightarrow> envty set" where
  "epinsts \<Gamma> = {E. erow E = eprow \<Gamma> \<and> edom E = epdom \<Gamma> \<and>
     (\<forall>x \<sigma>. eplookup \<Gamma> x = Some \<sigma> \<longrightarrow> (\<exists>A. elookup E x = Some A \<and> A \<in> sinsts \<sigma>))}"

primrec uinsts :: "upoly \<Rightarrow> ty set" where
  "uinsts (UGen \<sigma>) = sinsts \<sigma>"
| "uinsts (UEnv \<Gamma>) = TEnv ` epinsts \<Gamma>"

definition gen_inst :: "upoly \<Rightarrow> upoly \<Rightarrow> bool"  (infix "\<preceq>" 50) where
  "\<A> \<preceq> \<B> \<longleftrightarrow> uinsts \<B> \<subseteq> uinsts \<A>"

text \<open>For outermost-quantified environment types, which are general polytypes.\<close>

abbreviation gen_inst_env :: "senv \<Rightarrow> senv \<Rightarrow> bool"  (infix "\<preceq>\<^sub>e" 50) where
  "e \<preceq>\<^sub>e e' \<equiv> UGen (SEnv e) \<preceq> UGen (SEnv e')"

lemmas Definition_18 = sinsts_def epinsts_def uinsts.simps gen_inst_def

lemma sinsts_SEnv: "sinsts (SEnv e) = TEnv ` sinsts_env e"
  by (auto simp: sinsts_def sinsts_env_def)

lemma gen_inst_env_iff: "e \<preceq>\<^sub>e e' \<longleftrightarrow> sinsts_env e' \<subseteq> sinsts_env e"
  by (auto simp: gen_inst_def sinsts_SEnv)

lemma sinsts_env_nonempty: "sinsts_env e \<noteq> {}"
  unfolding sinsts_env_def by (auto intro: exI[of _ "\<lambda>_. TVar 0"])

lemma epinsts_nonempty: "epinsts \<Gamma> \<noteq> {}"
proof (cases \<Gamma>)
  case (EP m \<rho>)
  let ?E = "Env (fmmap (sinst (\<lambda>_. TVar 0)) m) \<rho>"
  have "?E \<in> epinsts \<Gamma>"
    using EP by (auto simp: epinsts_def sinsts_def intro: exI[of _ "\<lambda>_. TVar 0"])
  then show ?thesis by blast
qed

lemma uinsts_nonempty: "uinsts \<A> \<noteq> {}"
  by (cases \<A>) (auto simp: sinsts_nonempty epinsts_nonempty)

text \<open>An environment monotype has the instances \<open>{E}\<close> as a general polytype and as an
  environment polytype, so the identification of note G11 respects instances.\<close>

lemma epinsts_ep_mono [simp]: "epinsts (ep_mono E) = {E}"
proof -
  have "E' \<in> epinsts (ep_mono E) \<longleftrightarrow> E' = E" for E'
  proof
    assume E': "E' \<in> epinsts (ep_mono E)"
    show "E' = E"
    proof (rule env_eqI)
      show "erow E' = erow E" using E' by (simp add: epinsts_def)
      fix x
      show "elookup E' x = elookup E x"
      proof (cases "elookup E x")
        case None
        then have "x |\<notin>| edom E" by (simp add: elookup_None_iff)
        with E' have "x |\<notin>| edom E'" by (simp add: epinsts_def)
        then have "elookup E' x = None" by (simp add: elookup_None_iff)
        with None show ?thesis by simp
      next
        case (Some A)
        then have "eplookup (ep_mono E) x = Some (smono A)"
          by (cases E) simp
        with E' obtain A' where "elookup E' x = Some A'" "A' \<in> sinsts (smono A)"
          unfolding epinsts_def by blast
        with Some show ?thesis by simp
      qed
    qed
  next
    assume "E' = E"
    then show "E' \<in> epinsts (ep_mono E)"
      by (cases E) (auto simp: epinsts_def)
  qed
  then show ?thesis by blast
qed

lemma uinsts_ucanon [simp]: "uinsts (ucanon \<A>) = uinsts \<A>"
proof (induction \<A> rule: ucanon.induct)
  case (1 m \<rho>)
  show ?case
  proof (cases "sbnd_env (SE m \<rho>) = {}")
    case True
    then obtain E where E: "SE m \<rho> = smono_env E"
      using sbnd_env_empty_iff by blast
    then have "ucanon (UGen (SEnv (SE m \<rho>))) = UEnv (ep_mono E)"
      by simp
    moreover have "uinsts (UGen (SEnv (SE m \<rho>))) = {TEnv E}"
      using E by (metis sinsts_smono smono.simps(2) uinsts.simps(1))
    ultimately show ?thesis by simp
  next
    case False
    then show ?thesis by (simp only: ucanon.simps if_False)
  qed
qed simp_all

lemma uinsts_ug [simp]: "uinsts (ug \<sigma>) = sinsts \<sigma>"
  by (simp add: ug_def)

text \<open>The three conditions of Definition 18.\<close>

lemma Definition_18_cond1:
  assumes "\<And>i. valid_ty (f i)"
  shows "UGen \<sigma> \<preceq> UGen (smono (sinst f \<sigma>))"
  using assms by (auto simp: gen_inst_def sinsts_def)

lemma Definition_18_cond2:
  "UGen \<sigma> \<preceq> UGen \<tau> \<longleftrightarrow> (\<forall>A. UGen \<tau> \<preceq> UGen (smono A) \<longrightarrow> UGen \<sigma> \<preceq> UGen (smono A))"
  by (auto simp: gen_inst_def)

lemma Definition_18_cond3:
  assumes "fmdom m = fmdom m'"
  shows "UEnv (EP m \<rho>) \<preceq> UEnv (EP m' \<rho>) \<longleftrightarrow>
    (\<forall>x \<sigma> \<tau>. fmlookup m x = Some \<sigma> \<longrightarrow> fmlookup m' x = Some \<tau> \<longrightarrow> UGen \<sigma> \<preceq> UGen \<tau>)"
proof
  assume le: "UEnv (EP m \<rho>) \<preceq> UEnv (EP m' \<rho>)"
  show "\<forall>x \<sigma> \<tau>. fmlookup m x = Some \<sigma> \<longrightarrow> fmlookup m' x = Some \<tau> \<longrightarrow> UGen \<sigma> \<preceq> UGen \<tau>"
  proof (intro allI impI)
    fix x \<sigma> \<tau>
    assume \<sigma>: "fmlookup m x = Some \<sigma>" and \<tau>: "fmlookup m' x = Some \<tau>"
    show "UGen \<sigma> \<preceq> UGen \<tau>"
      unfolding gen_inst_def uinsts.simps
    proof
      fix A
      assume A: "A \<in> sinsts \<tau>"
      obtain E where E: "E \<in> epinsts (EP m' \<rho>)"
        using epinsts_nonempty by blast
      let ?E = "\<lbrace>x : A\<rbrace> env_drop x E"
      have E_row: "erow E = \<rho>" and E_dom: "edom E = fmdom m'"
        and E_b: "\<And>y \<sigma>'. fmlookup m' y = Some \<sigma>' \<Longrightarrow> \<exists>A'. elookup E y = Some A' \<and> A' \<in> sinsts \<sigma>'"
        using E by (auto simp: epinsts_def)
      have x_dom: "x |\<in>| fmdom m'"
        using \<tau> by (rule fmdomI)
      have "?E \<in> epinsts (EP m' \<rho>)"
        unfolding epinsts_def
      proof (intro CollectI conjI allI impI)
        show "erow ?E = eprow (EP m' \<rho>)" using E_row by simp
        show "edom ?E = epdom (EP m' \<rho>)" using E_dom x_dom by auto
        fix y \<sigma>'
        assume y: "eplookup (EP m' \<rho>) y = Some \<sigma>'"
        show "\<exists>A'. elookup ?E y = Some A' \<and> A' \<in> sinsts \<sigma>'"
        proof (cases "y = x")
          case True
          with y \<tau> A show ?thesis by simp
        next
          case False
          with y E_b show ?thesis by simp
        qed
      qed
      then have "TEnv ?E \<in> TEnv ` epinsts (EP m \<rho>)"
        using le by (auto simp: gen_inst_def)
      then have "?E \<in> epinsts (EP m \<rho>)" by auto
      then have "\<forall>y \<sigma>'. eplookup (EP m \<rho>) y = Some \<sigma>' \<longrightarrow> (\<exists>A'. elookup ?E y = Some A' \<and> A' \<in> sinsts \<sigma>')"
        by (simp add: epinsts_def)
      moreover have "eplookup (EP m \<rho>) x = Some \<sigma>"
        using \<sigma> by simp
      ultimately have "\<exists>A'. elookup ?E x = Some A' \<and> A' \<in> sinsts \<sigma>"
        by blast
      then show "A \<in> sinsts \<sigma>" by simp
    qed
  qed
next
  assume H: "\<forall>x \<sigma> \<tau>. fmlookup m x = Some \<sigma> \<longrightarrow> fmlookup m' x = Some \<tau> \<longrightarrow> UGen \<sigma> \<preceq> UGen \<tau>"
  show "UEnv (EP m \<rho>) \<preceq> UEnv (EP m' \<rho>)"
    unfolding gen_inst_def uinsts.simps
  proof
    fix T
    assume "T \<in> TEnv ` epinsts (EP m' \<rho>)"
    then obtain E where T: "T = TEnv E" and E: "E \<in> epinsts (EP m' \<rho>)" by blast
    have "E \<in> epinsts (EP m \<rho>)"
      unfolding epinsts_def
    proof (intro CollectI conjI allI impI)
      show "erow E = eprow (EP m \<rho>)" and "edom E = epdom (EP m \<rho>)"
        using E assms by (simp_all add: epinsts_def)
      fix x \<sigma>
      assume \<sigma>: "eplookup (EP m \<rho>) x = Some \<sigma>"
      then have "x |\<in>| fmdom m'"
        using assms by (auto intro: fmdomI)
      then obtain \<tau> where \<tau>: "fmlookup m' x = Some \<tau>"
        by (auto simp: fmlookup_dom_iff)
      with E obtain A where "elookup E x = Some A" "A \<in> sinsts \<tau>"
        by (auto simp: epinsts_def)
      moreover have "sinsts \<tau> \<subseteq> sinsts \<sigma>"
        using H \<sigma> \<tau> by (auto simp: gen_inst_def)
      ultimately show "\<exists>A. elookup E x = Some A \<and> A \<in> sinsts \<sigma>" by blast
    qed
    with T show "T \<in> TEnv ` epinsts (EP m \<rho>)" by blast
  qed
qed

text \<open>The examples after Definition 18: \<open>\<forall>\<alpha>.\<alpha> \<rightarrow> \<alpha> \<le> \<forall>\<alpha>.(\<alpha> \<rightarrow> \<alpha>) \<rightarrow> (\<alpha> \<rightarrow> \<alpha>)\<close>, and
  \<open>\<forall>\<alpha>.({x : \<alpha> \<rightarrow> \<alpha>}\<rho>)\<close> and \<open>{x : \<forall>\<alpha>.\<alpha> \<rightarrow> \<alpha>}\<rho>\<close> are generic instances of each other, although
  they are different united polytypes (\<open>\<preceq>\<close> is not anti-symmetric).\<close>

lemma example_4_1_gen_inst:
  "UGen (SFun (SBnd 0) (SBnd 0)) \<preceq> UGen (SFun (SFun (SBnd 0) (SBnd 0)) (SFun (SBnd 0) (SBnd 0)))"
proof -
  have "sinst f (SFun (SFun (SBnd 0) (SBnd 0)) (SFun (SBnd 0) (SBnd 0))) =
      sinst (\<lambda>_. f 0 \<rightarrow> f 0) (SFun (SBnd 0) (SBnd 0))" for f
    by simp
  then show ?thesis
    by (auto simp: gen_inst_def sinsts_def)
qed

lemma example_4_1_not_antisym:
  fixes x :: var and \<rho> :: evar
  defines "\<A> \<equiv> UGen (SEnv (SE (fmupd x (SFun (SBnd 0) (SBnd 0)) fmempty) \<rho>))"
    and "\<B> \<equiv> UEnv (EP (fmupd x (SFun (SBnd 0) (SBnd 0)) fmempty) \<rho>)"
  shows "\<A> \<preceq> \<B>" and "\<B> \<preceq> \<A>" and "\<A> \<noteq> \<B>"
proof -
  have "uinsts \<A> = uinsts \<B>"
  proof -
    have "uinsts \<A> = {TEnv (Env (fmupd x (B \<rightarrow> B) fmempty) \<rho>) |B. valid_ty B}"
    proof -
      have "sinst_env f (SE (fmupd x (SFun (SBnd 0) (SBnd 0)) fmempty) \<rho>) =
          Env (fmupd x (f 0 \<rightarrow> f 0) fmempty) \<rho>" for f
        by (simp add: fmmap_fmupd)
      then show ?thesis
        unfolding \<A>_def by (auto simp: sinsts_SEnv sinsts_env_def intro: exI[of _ "\<lambda>_. _"])
    qed
    moreover have "uinsts \<B> = {TEnv (Env (fmupd x (B \<rightarrow> B) fmempty) \<rho>) |B. valid_ty B}"
    proof -
      have "E \<in> epinsts (EP (fmupd x (SFun (SBnd 0) (SBnd 0)) fmempty) \<rho>) \<longleftrightarrow>
          (\<exists>B. valid_ty B \<and> E = Env (fmupd x (B \<rightarrow> B) fmempty) \<rho>)" for E
      proof
        assume E: "E \<in> epinsts (EP (fmupd x (SFun (SBnd 0) (SBnd 0)) fmempty) \<rho>)"
        have "eplookup (EP (fmupd x (SFun (SBnd 0) (SBnd 0)) fmempty) \<rho>) x = Some (SFun (SBnd 0) (SBnd 0))"
          by simp
        with E obtain A where A: "elookup E x = Some A" "A \<in> sinsts (SFun (SBnd 0) (SBnd 0))"
          unfolding epinsts_def by blast
        then obtain B where B: "valid_ty B" "A = B \<rightarrow> B"
          by (auto simp: sinsts_def)
        have "E = Env (fmupd x (B \<rightarrow> B) fmempty) \<rho>"
        proof (rule env_eqI)
          show "erow E = erow (Env (fmupd x (B \<rightarrow> B) fmempty) \<rho>)"
            using E by (simp add: epinsts_def)
          fix y
          show "elookup E y = elookup (Env (fmupd x (B \<rightarrow> B) fmempty) \<rho>) y"
          proof (cases "y = x")
            case True
            with A B show ?thesis by simp
          next
            case False
            then have "y |\<notin>| edom E"
              using E by (simp add: epinsts_def)
            with False show ?thesis by (simp add: elookup_None_iff)
          qed
        qed
        with B show "\<exists>B. valid_ty B \<and> E = Env (fmupd x (B \<rightarrow> B) fmempty) \<rho>" by blast
      next
        assume "\<exists>B. valid_ty B \<and> E = Env (fmupd x (B \<rightarrow> B) fmempty) \<rho>"
        then obtain B where "valid_ty B" "E = Env (fmupd x (B \<rightarrow> B) fmempty) \<rho>" by blast
        then show "E \<in> epinsts (EP (fmupd x (SFun (SBnd 0) (SBnd 0)) fmempty) \<rho>)"
          by (auto simp: epinsts_def sinsts_def intro: exI[of _ "\<lambda>_. B"])
      qed
      then show ?thesis
        unfolding \<B>_def by (auto simp: image_iff)
    qed
    ultimately show ?thesis by simp
  qed
  then show "\<A> \<preceq> \<B>" and "\<B> \<preceq> \<A>"
    by (simp_all add: gen_inst_def)
  show "\<A> \<noteq> \<B>"
    by (simp add: \<A>_def \<B>_def)
qed

subsection \<open>Lemma 1\<close>

lemma gen_inst_refl [simp]: "\<A> \<preceq> \<A>"
  by (simp add: gen_inst_def)

lemma gen_inst_trans [trans]: "\<A> \<preceq> \<B> \<Longrightarrow> \<B> \<preceq> \<C> \<Longrightarrow> \<A> \<preceq> \<C>"
  by (auto simp: gen_inst_def)

lemmas Lemma_1 = gen_inst_refl gen_inst_trans


subsection \<open>Lemma 2\<close>

text \<open>A type substitution preserves the generic instance relation between general polytypes
  and between environment polytypes (note G20: pairs of different classes are not needed).
  For an instance \<open>A\<close> of \<open>\<tau>\<theta>\<close>, the indices of \<open>\<tau>\<close> are first instantiated by fresh type
  variables, which the substitution then maps as \<open>A\<close> requires (\<open>sinsts_ssubst_fresh\<close>); this is
  the renaming of the bound variables apart from \<open>var(\<theta>)\<close> in the paper's proof.\<close>

definition subst_ext :: "subst \<Rightarrow> (nat \<Rightarrow> tvar) \<Rightarrow> nat set \<Rightarrow> (nat \<Rightarrow> ty) \<Rightarrow> subst" where
  "subst_ext \<theta> h S f =
    (\<lambda>\<beta>. if \<beta> \<in> h ` S then f (inv_into S h \<beta>) else fst \<theta> \<beta>, snd \<theta>)"

text \<open>A valid substitution stays valid if its images of finitely many type variables are
  replaced by well-formed types (formalization only; used for \<open>subst_ext\<close> and for the
  substitutions \<open>qsubst\<close>, \<open>ren_subst\<close> and \<open>swap_subst\<close> of theory \<open>Syntax_Directed\<close>).\<close>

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
  moreover have "finite (sdom \<theta> \<union> Inl ` S)"
    using assms(1,3) by (simp add: valid_substD(5))
  ultimately have "finite (sdom (g, snd \<theta>))"
    by (rule finite_subset)
  then show ?thesis
    using assms(1) vg by (simp add: valid_subst_def)
qed

lemma valid_subst_ext:
  assumes "valid_subst \<theta>" and "\<And>i. valid_ty (f i)" and "finite S"
  shows "valid_subst (subst_ext \<theta> h S f)"
  unfolding subst_ext_def
  by (rule valid_subst_fst[where S = "h ` S", OF assms(1)])
    (simp_all add: assms(2,3) valid_substD(1)[OF assms(1)])

lemma sinsts_ssubst_fresh:
  assumes \<theta>: "valid_subst \<theta>" and A: "A \<in> sinsts (ssubst \<theta> \<tau>)" and X: "finite X"
  obtains \<theta>' B where "valid_subst \<theta>'" and "B \<in> sinsts \<tau>" and "A = tsubst \<theta>' B"
    and "\<And>\<beta>. \<beta> \<in> X \<Longrightarrow> fst \<theta>' \<beta> = fst \<theta> \<beta>" and "snd \<theta>' = snd \<theta>"
proof -
  from A obtain f where f: "\<And>i. valid_ty (f i)" and A_eq: "A = sinst f (ssubst \<theta> \<tau>)"
    by (auto simp: sinsts_def)
  define Y where "Y = X \<union> Ftv \<tau>"
  define h where "h = fresh_tvar Y"
  have hY: "h i \<notin> Y" for i
    unfolding h_def by (rule fresh_tvar_notin) (simp add: Y_def X)
  have injh: "inj h"
    by (simp add: h_def inj_fresh_tvar)
  let ?S = "sbnd \<tau>"
  define \<theta>' where "\<theta>' = subst_ext \<theta> h ?S f"
  have v: "valid_subst \<theta>'"
    unfolding \<theta>'_def using \<theta> f by (rule valid_subst_ext) simp
  have \<theta>'_h: "fst \<theta>' (h i) = f i" if "i \<in> ?S" for i
    using that injh by (auto simp: \<theta>'_def subst_ext_def inv_into_f_f[OF inj_on_subset[OF injh]])
  have \<theta>'_X: "fst \<theta>' \<beta> = fst \<theta> \<beta>" if "\<beta> \<in> Y" for \<beta>
    using that hY by (auto simp: \<theta>'_def subst_ext_def)
  have snd': "snd \<theta>' = snd \<theta>"
    by (simp add: \<theta>'_def subst_ext_def)
  let ?B = "sinst (\<lambda>i. TVar (h i)) \<tau>"
  have B: "?B \<in> sinsts \<tau>"
    by (auto simp: sinsts_def)
  have agree: "sagree \<theta>' \<theta> (sftv \<tau>)"
    unfolding sagree_def using \<theta>'_X snd' by (auto simp: Y_def)
  have "tsubst \<theta>' ?B = sinst (\<lambda>i. tsubst \<theta>' (TVar (h i))) (ssubst \<theta>' \<tau>)"
    by (rule sinst_ssubst[symmetric])
  also have "\<dots> = sinst (\<lambda>i. fst \<theta>' (h i)) (ssubst \<theta> \<tau>)"
    using agree by (simp add: ssubst_cong)
  also have "\<dots> = sinst f (ssubst \<theta> \<tau>)"
  proof (rule sinst_cong)
    fix i
    assume "i \<in> sbnd (ssubst \<theta> \<tau>)"
    then have "i \<in> ?S"
      using sbnd_ssubst_subset by blast
    then show "fst \<theta>' (h i) = f i" by (rule \<theta>'_h)
  qed
  finally have "A = tsubst \<theta>' ?B"
    using A_eq by simp
  moreover have "fst \<theta>' \<beta> = fst \<theta> \<beta>" if "\<beta> \<in> X" for \<beta>
    using that by (intro \<theta>'_X) (simp add: Y_def)
  ultimately show ?thesis
    using that v B snd' by blast
qed

theorem Lemma_2_gen:
  assumes le: "UGen \<sigma> \<preceq> UGen \<tau>" and \<theta>: "valid_subst \<theta>"
  shows "UGen (ssubst \<theta> \<sigma>) \<preceq> UGen (ssubst \<theta> \<tau>)"
  unfolding gen_inst_def uinsts.simps
proof
  fix A
  assume A0: "A \<in> sinsts (ssubst \<theta> \<tau>)"
  obtain \<theta>' B where v: "valid_subst \<theta>'" and B: "B \<in> sinsts \<tau>" and A: "A = tsubst \<theta>' B"
    and agree1: "\<And>\<beta>. \<beta> \<in> Ftv \<sigma> \<Longrightarrow> fst \<theta>' \<beta> = fst \<theta> \<beta>" and snd': "snd \<theta>' = snd \<theta>"
    using sinsts_ssubst_fresh[OF \<theta> A0 finite_Ftv[of \<sigma>]] by blast
  have "B \<in> sinsts \<sigma>"
    using B le by (auto simp: gen_inst_def)
  then obtain g where g: "\<And>i. valid_ty (g i)" and Bg: "B = sinst g \<sigma>"
    by (auto simp: sinsts_def)
  have "A = sinst (\<lambda>i. tsubst \<theta>' (g i)) (ssubst \<theta>' \<sigma>)"
    using A Bg by (simp add: sinst_ssubst)
  also have "ssubst \<theta>' \<sigma> = ssubst \<theta> \<sigma>"
    by (rule ssubst_cong) (auto simp: sagree_def agree1 snd')
  finally have "A = sinst (\<lambda>i. tsubst \<theta>' (g i)) (ssubst \<theta> \<sigma>)" .
  moreover have "\<forall>i. valid_ty (tsubst \<theta>' (g i))"
    using v g by (simp add: valid_tsubst)
  ultimately show "A \<in> sinsts (ssubst \<theta> \<sigma>)"
    unfolding sinsts_def by blast
qed

lemma gen_inst_UEnv_row_dom:
  assumes "UEnv \<Gamma> \<preceq> UEnv \<Gamma>'"
  shows "eprow \<Gamma> = eprow \<Gamma>'" and "epdom \<Gamma> = epdom \<Gamma>'"
proof -
  obtain E where E: "E \<in> epinsts \<Gamma>'"
    using epinsts_nonempty by blast
  with assms have "E \<in> epinsts \<Gamma>"
    by (auto simp: gen_inst_def)
  with E show "eprow \<Gamma> = eprow \<Gamma>'" and "epdom \<Gamma> = epdom \<Gamma>'"
    by (simp_all add: epinsts_def)
qed

lemma Lemma_2_env_EP:
  assumes le: "UEnv (EP m \<rho>) \<preceq> UEnv (EP m' \<rho>')" and \<theta>: "valid_subst \<theta>"
  shows "UEnv (epsubst \<theta> (EP m \<rho>)) \<preceq> UEnv (epsubst \<theta> (EP m' \<rho>'))"
proof -
  have \<rho>: "\<rho>' = \<rho>" and dom: "fmdom m = fmdom m'"
    using gen_inst_UEnv_row_dom[OF le] by simp_all
  have bind: "UGen \<sigma> \<preceq> UGen \<tau>" if "fmlookup m x = Some \<sigma>" "fmlookup m' x = Some \<tau>" for x \<sigma> \<tau>
    using le \<rho> Definition_18_cond3[OF dom] that by blast
  have lk: "eplookup (epsubst \<theta> (EP n \<rho>)) x = (case elookup (snd \<theta> \<rho>) x of Some A \<Rightarrow> Some (smono A)
      | None \<Rightarrow> map_option (ssubst \<theta>) (fmlookup n x))" for n x
    unfolding eplookup_epsubst eprow.simps eplookup.simps ..
  show ?thesis
    unfolding gen_inst_def uinsts.simps
  proof
    fix T
    assume "T \<in> TEnv ` epinsts (epsubst \<theta> (EP m' \<rho>'))"
    then obtain E where T: "T = TEnv E" and E: "E \<in> epinsts (epsubst \<theta> (EP m' \<rho>))"
      using \<rho> by blast
    have E_b: "\<exists>A. elookup E x = Some A \<and> A \<in> sinsts \<tau>'"
      if "eplookup (epsubst \<theta> (EP m' \<rho>)) x = Some \<tau>'" for x \<tau>'
      using E that unfolding epinsts_def by blast
    have "E \<in> epinsts (epsubst \<theta> (EP m \<rho>))"
      unfolding epinsts_def
    proof (intro CollectI conjI allI impI)
      show "erow E = eprow (epsubst \<theta> (EP m \<rho>))" and "edom E = epdom (epsubst \<theta> (EP m \<rho>))"
        using E dom by (simp_all add: epinsts_def epdom_epsubst)
      fix x \<sigma>'
      assume x: "eplookup (epsubst \<theta> (EP m \<rho>)) x = Some \<sigma>'"
      have xm: "(case elookup (snd \<theta> \<rho>) x of Some A \<Rightarrow> Some (smono A)
          | None \<Rightarrow> map_option (ssubst \<theta>) (fmlookup m x)) = Some \<sigma>'"
        using x by (simp only: lk)
      have lk': "eplookup (epsubst \<theta> (EP m' \<rho>)) x = (case elookup (snd \<theta> \<rho>) x of Some A \<Rightarrow> Some (smono A)
          | None \<Rightarrow> map_option (ssubst \<theta>) (fmlookup m' x))"
        by (rule lk)
      show "\<exists>A. elookup E x = Some A \<and> A \<in> sinsts \<sigma>'"
      proof (cases "elookup (snd \<theta> \<rho>) x")
        case (Some B)
        with xm have "\<sigma>' = smono B"
          by simp
        moreover have "eplookup (epsubst \<theta> (EP m' \<rho>)) x = Some (smono B)"
          unfolding lk' using Some by simp
        then have "\<exists>A. elookup E x = Some A \<and> A \<in> sinsts (smono B)"
          by (rule E_b)
        ultimately show ?thesis by simp
      next
        case None
        with xm obtain \<sigma> where \<sigma>: "fmlookup m x = Some \<sigma>" and \<sigma>': "\<sigma>' = ssubst \<theta> \<sigma>"
          by auto
        have "x |\<in>| fmdom m'"
          using \<sigma> dom by (auto intro: fmdomI)
        then obtain \<tau> where \<tau>: "fmlookup m' x = Some \<tau>"
          by (auto simp: fmlookup_dom_iff)
        have "eplookup (epsubst \<theta> (EP m' \<rho>)) x = Some (ssubst \<theta> \<tau>)"
          unfolding lk' using None \<tau> by simp
        then obtain A where A: "elookup E x = Some A" "A \<in> sinsts (ssubst \<theta> \<tau>)"
          using E_b by blast
        have "UGen (ssubst \<theta> \<sigma>) \<preceq> UGen (ssubst \<theta> \<tau>)"
          using bind[OF \<sigma> \<tau>] \<theta> by (rule Lemma_2_gen)
        with A have "A \<in> sinsts (ssubst \<theta> \<sigma>)"
          by (auto simp: gen_inst_def)
        with A \<sigma>' show ?thesis by blast
      qed
    qed
    with T show "T \<in> TEnv ` epinsts (epsubst \<theta> (EP m \<rho>))" by blast
  qed
qed

theorem Lemma_2_env:
  assumes "UEnv \<Gamma> \<preceq> UEnv \<Gamma>'" and "valid_subst \<theta>"
  shows "UEnv (epsubst \<theta> \<Gamma>) \<preceq> UEnv (epsubst \<theta> \<Gamma>')"
  using assms by (cases \<Gamma>; cases \<Gamma>') (simp only: Lemma_2_env_EP)

lemmas Lemma_2 = Lemma_2_gen Lemma_2_env

end
