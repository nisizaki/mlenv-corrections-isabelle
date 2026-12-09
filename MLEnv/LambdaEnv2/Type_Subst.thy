theory Type_Subst
  imports Typing
begin

section \<open>Substitutions on types (Section 6.2)\<close>

text \<open>
  Definitions 5.1, 5.4 and 5.5 and Propositions 5.2, 5.3 and 5.5.1 of
  \<^verbatim>\<open>md-restructured/6-2-revised2.md\<close>, the examples in that section, and the substitution
  example in the text of Definition 2.1 (\<^verbatim>\<open>md-restructured/4-1.md\<close>).  This is part 2: the
  typing rules Lam and Extn are those of theory \<open>Typing\<close> (note F9).
\<close>

subsection \<open>Definition 5.1: substitutions\<close>

text \<open>
  A substitution is a pair of a function from type variables to types and a function from
  environment type variables to environment types (decision 2 of \<^verbatim>\<open>PLAN.md\<close>, 11.2):
  \<open>\<alpha>\<^sup>\<theta>\<close> is \<open>fst \<theta> \<alpha>\<close> and \<open>\<rho>\<^sup>\<theta>\<close> is \<open>snd \<theta> \<rho>\<close>.  \<open>tsubst \<theta> A\<close> and \<open>esubst \<theta> E\<close> are \<open>A\<^sup>\<theta>\<close> and \<open>E\<^sup>\<theta>\<close>.
  For \<open>E = Env m \<rho>\<close>, the bindings of \<open>E\<^sup>\<theta>\<close> are those of \<open>m\<close>, with \<open>\<theta>\<close> applied to their types,
  together with the bindings of \<open>\<rho>\<^sup>\<theta>\<close>, and the environment type variable of \<open>E\<^sup>\<theta>\<close> is that of
  \<open>\<rho>\<^sup>\<theta>\<close>.  For a valid substitution and a valid environment type the two sets of bindings are
  disjoint (\<open>esubst_disjoint\<close>), and \<open>E\<^sup>\<theta>\<close> is the environment type of the text
  (\<open>esubst_env_of\<close>).  The value of the union \<open>++\<^sub>f\<close> of finite maps is relied on only for such
  arguments; otherwise the bindings of \<open>\<rho>\<^sup>\<theta>\<close> override those of \<open>m\<close>.

  A substitution is valid if its images are types and environment types in the sense of
  Definition 2.1, the two conditions of Definition 5.1 on environment type variables hold,
  and its domain is finite.  (The third condition of Definition 5.1 is part of the validity
  of the image; see \<open>valid_substD\<close>.)
\<close>

type_synonym subst = "(tvar \<Rightarrow> ty) \<times> (evar \<Rightarrow> envty)"

primrec ebinds :: "envty \<Rightarrow> (var, ty) fmap" where
  "ebinds (Env m \<rho>) = m"

lemma Env_ebinds_erow [simp]: "Env (ebinds E) (erow E) = E"
  by (cases E) simp

lemma fmdom_ebinds [simp]: "fmdom (ebinds E) = edom E"
  by (cases E) simp

lemma fmlookup_ebinds [simp]: "fmlookup (ebinds E) = elookup E"
  by (cases E) simp

primrec tsubst :: "subst \<Rightarrow> ty \<Rightarrow> ty" and esubst :: "subst \<Rightarrow> envty \<Rightarrow> envty" where
  "tsubst \<theta> (TVar \<alpha>) = fst \<theta> \<alpha>"
| "tsubst \<theta> (TEnv E) = TEnv (esubst \<theta> E)"
| "tsubst \<theta> (A \<rightarrow> B) = tsubst \<theta> A \<rightarrow> tsubst \<theta> B"
| "esubst \<theta> (Env m \<rho>) = Env (fmmap (tsubst \<theta>) m ++\<^sub>f ebinds (snd \<theta> \<rho>)) (erow (snd \<theta> \<rho>))"

definition sdom :: "subst \<Rightarrow> (tvar + evar) set" where
  "sdom \<theta> = Inl ` {\<alpha>. fst \<theta> \<alpha> \<noteq> TVar \<alpha>} \<union> Inr ` {\<rho>. snd \<theta> \<rho> \<noteq> Env fmempty \<rho>}"

definition valid_subst :: "subst \<Rightarrow> bool" where
  "valid_subst \<theta> \<longleftrightarrow>
    (\<forall>\<alpha>. valid_ty (fst \<theta> \<alpha>)) \<and>
    (\<forall>\<rho>. valid_env (snd \<theta> \<rho>) \<and> edom (snd \<theta> \<rho>) |\<inter>| pvar \<rho> = {||} \<and>
      pvar \<rho> |\<subseteq>| pvar (erow (snd \<theta> \<rho>))) \<and>
    finite (sdom \<theta>)"

lemmas Definition_5_1 = tsubst.simps esubst.simps sdom_def valid_subst_def

lemma valid_substD:
  assumes "valid_subst \<theta>"
  shows "valid_ty (fst \<theta> \<alpha>)" and "valid_env (snd \<theta> \<rho>)"
    and "edom (snd \<theta> \<rho>) |\<inter>| pvar \<rho> = {||}" and "pvar \<rho> |\<subseteq>| pvar (erow (snd \<theta> \<rho>))"
    and "finite (sdom \<theta>)"
  using assms by (simp_all add: valid_subst_def)

text \<open>The third condition of Definition 5.1: the variables bound in \<open>\<rho>\<^sup>\<theta>\<close> are prohibited
  variables of its environment type variable.\<close>

lemma valid_subst_cond3: "valid_subst \<theta> \<Longrightarrow> edom (snd \<theta> \<rho>) |\<subseteq>| pvar (erow (snd \<theta> \<rho>))"
  using valid_substD(2)[of \<theta> \<rho>] by (cases "snd \<theta> \<rho>") simp

lemma in_sdom_iff:
  "Inl \<alpha> \<in> sdom \<theta> \<longleftrightarrow> fst \<theta> \<alpha> \<noteq> TVar \<alpha>"
  "Inr \<rho> \<in> sdom \<theta> \<longleftrightarrow> snd \<theta> \<rho> \<noteq> Env fmempty \<rho>"
  by (auto simp: sdom_def)

text \<open>The identity substitution, and substitution into an environment type variable.\<close>

definition id_subst :: subst where
  "id_subst = (TVar, \<lambda>\<rho>. Env fmempty \<rho>)"

lemma tsubst_id [simp]: "tsubst id_subst A = A"
  and esubst_id [simp]: "esubst id_subst E = E"
proof (induction A and E)
  case (Env m \<rho>)
  then have "fmmap (tsubst id_subst) m = m"
    by (intro fmap.map_ident_strong) simp
  then show ?case
    by (simp add: id_subst_def)
qed (simp_all add: id_subst_def)

lemma valid_id_subst [simp]: "valid_subst id_subst"
  by (simp add: valid_subst_def id_subst_def sdom_def)

lemma esubst_var [simp]: "esubst \<theta> (Env fmempty \<rho>) = snd \<theta> \<rho>"
  by simp

lemma erow_esubst [simp]: "erow (esubst \<theta> E) = erow (snd \<theta> (erow E))"
  by (cases E) simp

lemma ebinds_esubst: "ebinds (esubst \<theta> E) = fmmap (tsubst \<theta>) (ebinds E) ++\<^sub>f ebinds (snd \<theta> (erow E))"
  by (cases E) simp

lemma edom_esubst: "edom (esubst \<theta> E) = edom E |\<union>| edom (snd \<theta> (erow E))"
  by (cases E) (simp flip: fmdom_ebinds)

lemma elookup_esubst:
  "elookup (esubst \<theta> E) x =
    (if x |\<in>| edom (snd \<theta> (erow E)) then elookup (snd \<theta> (erow E)) x
     else map_option (tsubst \<theta>) (elookup E x))"
  by (cases E) (simp flip: fmdom_ebinds fmlookup_ebinds)

subsection \<open>Proposition 5.2\<close>

lemma esubst_disjoint:
  assumes "valid_subst \<theta>" and "valid_env E"
  shows "edom E |\<inter>| edom (snd \<theta> (erow E)) = {||}"
proof -
  obtain m \<rho> where E: "E = Env m \<rho>"
    by (cases E)
  have "edom E |\<subseteq>| pvar \<rho>"
    using assms(2) E by simp
  moreover have "edom (snd \<theta> \<rho>) |\<inter>| pvar \<rho> = {||}"
    using assms(1) by (rule valid_substD)
  ultimately show ?thesis
    using E by auto
qed

lemma valid_tsubst: "valid_subst \<theta> \<Longrightarrow> valid_ty A \<Longrightarrow> valid_ty (tsubst \<theta> A)"
  and valid_esubst: "valid_subst \<theta> \<Longrightarrow> valid_env E \<Longrightarrow> valid_env (esubst \<theta> E)"
proof (induction A and E)
  case (TVar \<alpha>)
  then show ?case
    by (simp add: valid_substD)
next
  case (TEnv E)
  then show ?case
    by simp
next
  case (TFun A B)
  then show ?case
    by simp
next
  case (Env m \<rho>)
  obtain m' \<rho>' where th: "snd \<theta> \<rho> = Env m' \<rho>'"
    by (cases "snd \<theta> \<rho>")
  have v': "valid_env (Env m' \<rho>')" and pv: "pvar \<rho> |\<subseteq>| pvar \<rho>'"
    using valid_substD(2,4)[OF Env.prems(1), of \<rho>] th by simp_all
  have dom: "fmdom m |\<subseteq>| pvar \<rho>" and vals: "\<And>x A. fmlookup m x = Some A \<Longrightarrow> valid_ty A"
    using Env.prems(2) by auto
  have "fmdom (fmmap (tsubst \<theta>) m ++\<^sub>f m') |\<subseteq>| pvar \<rho>'"
    using dom pv v' by auto
  moreover have "valid_ty B" if hB: "fmlookup (fmmap (tsubst \<theta>) m ++\<^sub>f m') x = Some B" for x B
  proof (cases "x |\<in>| fmdom m'")
    case True
    then show ?thesis
      using hB v' by auto
  next
    case False
    then obtain A where A: "fmlookup m x = Some A" and B: "B = tsubst \<theta> A"
      using hB by auto
    have "A \<in> fmran' m"
      using A by (auto simp: fmlookup_ran'_iff)
    then show ?thesis
      using Env.IH Env.prems(1) vals[OF A] B by blast
  qed
  ultimately show ?case
    using th by auto
qed

text \<open>With finite maps, \<open>valid_esubst\<close> alone does not say that no \<open>x\<^sub>i\<close> equals a \<open>y\<^sub>j\<close> in the
  proof of Proposition 5.2, since \<open>++\<^sub>f\<close> would merge such bindings.  This is
  \<open>esubst_disjoint\<close>, which uses the first condition of Definition 5.1.\<close>

lemmas Proposition_5_2 = valid_esubst valid_tsubst esubst_disjoint

subsection \<open>Proposition 5.3: substitution preserves type judgements\<close>

lemma fmupd_fmadd_notin: "x |\<notin>| fmdom n \<Longrightarrow> fmupd x v m ++\<^sub>f n = fmupd x v (m ++\<^sub>f n)"
  by (rule fmap_ext) auto

lemma esubst_ext:
  assumes "valid_subst \<theta>" and "x |\<in>| pvar (erow E)"
  shows "esubst \<theta> (\<lbrace>x : A\<rbrace> E) = \<lbrace>x : tsubst \<theta> A\<rbrace> (esubst \<theta> E)"
proof -
  obtain m \<rho> where E: "E = Env m \<rho>"
    by (cases E)
  have "x |\<notin>| edom (snd \<theta> \<rho>)"
    using valid_substD(3)[OF assms(1), of \<rho>] assms(2) E by auto
  then show ?thesis
    using E by (simp add: fmmap_fmupd fmupd_fmadd_notin)
qed

text \<open>The equation \<open>({x\<^sub>1:A\<^sub>1}\<cdots>{x\<^sub>n:A\<^sub>n}\<rho>)\<^sup>\<theta> = {x\<^sub>1:A\<^sub>1\<^sup>\<theta>}\<cdots>{x\<^sub>n:A\<^sub>n\<^sup>\<theta>}\<rho>\<^sup>\<theta>\<close> of Definition 5.1, for
  bindings written as a list (\<open>env_of\<close> of theory \<open>Types\<close>).\<close>

lemma esubst_env_of:
  assumes "valid_subst \<theta>" and "fst ` set bs \<subseteq> fset (pvar \<rho>)"
  shows "esubst \<theta> (env_of bs \<rho>) = foldr (\<lambda>(x, A) E. \<lbrace>x : tsubst \<theta> A\<rbrace> E) bs (snd \<theta> \<rho>)"
  using assms(2)
proof (induction bs)
  case (Cons b bs)
  obtain x A where b: "b = (x, A)"
    by (cases b)
  then have "x |\<in>| pvar (erow (env_of bs \<rho>))"
    using Cons.prems by simp
  then show ?case
    using Cons b esubst_ext[OF assms(1)] by simp
qed simp

lemma valid_ext_subst:
  assumes "valid_subst \<theta>" and "valid_ext x A E"
  shows "valid_ext x (tsubst \<theta> A) (esubst \<theta> E)"
proof -
  have x: "x |\<notin>| edom E" "x |\<in>| pvar (erow E)" and v: "valid_ty A" "valid_env E"
    using assms(2) by (simp_all add: valid_ext_iff)
  have "x |\<notin>| edom (snd \<theta> (erow E))"
    using valid_substD(3)[OF assms(1), of "erow E"] x(2) by auto
  moreover have "pvar (erow E) |\<subseteq>| pvar (erow (snd \<theta> (erow E)))"
    using assms(1) by (rule valid_substD)
  ultimately show ?thesis
    using x v assms(1) by (auto simp: valid_ext_iff edom_esubst valid_tsubst valid_esubst)
qed

theorem typing_subst: "E \<turnstile> M : A \<Longrightarrow> valid_subst \<theta> \<Longrightarrow> esubst \<theta> E \<turnstile> M : tsubst \<theta> A"
proof (induction rule: typing.induct)
  case (Var x A E)
  have "valid_ext x (tsubst \<theta> A) (esubst \<theta> E)"
    using Var by (rule valid_ext_subst[rotated])
  then have "\<lbrace>x : tsubst \<theta> A\<rbrace> (esubst \<theta> E) \<turnstile> Var x : tsubst \<theta> A"
    by (rule typing.Var)
  moreover have "esubst \<theta> (\<lbrace>x : A\<rbrace> E) = \<lbrace>x : tsubst \<theta> A\<rbrace> (esubst \<theta> E)"
    using Var by (intro esubst_ext) (simp_all add: valid_ext_iff)
  ultimately show ?case
    by simp
next
  case (App E M A B N)
  then show ?case
    by (auto intro: typing.App)
next
  case (Lam x A E M B C)
  have "esubst \<theta> (\<lbrace>x : A\<rbrace> E) = \<lbrace>x : tsubst \<theta> A\<rbrace> (esubst \<theta> E)"
    using Lam by (intro esubst_ext) (simp_all add: valid_ext_iff)
  then have "\<lbrace>x : tsubst \<theta> A\<rbrace> (esubst \<theta> E) \<turnstile> M : tsubst \<theta> B"
    using Lam.IH Lam.prems by simp
  moreover have "valid_ext x (tsubst \<theta> C) (esubst \<theta> E)"
    using Lam.prems Lam.hyps(2) by (rule valid_ext_subst)
  ultimately have "\<lbrace>x : tsubst \<theta> C\<rbrace> (esubst \<theta> E) \<turnstile> Lam x M : tsubst \<theta> (A \<rightarrow> B)"
    by (auto intro: typing.Lam)
  moreover have "esubst \<theta> (\<lbrace>x : C\<rbrace> E) = \<lbrace>x : tsubst \<theta> C\<rbrace> (esubst \<theta> E)"
    using Lam by (intro esubst_ext) (simp_all add: valid_ext_iff)
  ultimately show ?case
    by simp
next
  case (Id E)
  then show ?case
    by (auto intro: typing.Id valid_esubst)
next
  case (Comp E N E' M A)
  then show ?case
    by (auto intro: typing.Comp)
next
  case (Extn E M A N x C E')
  have "esubst \<theta> (\<lbrace>x : A\<rbrace> E') = \<lbrace>x : tsubst \<theta> A\<rbrace> (esubst \<theta> E')"
    using Extn by (intro esubst_ext) (simp_all add: valid_ext_iff)
  moreover have "esubst \<theta> (\<lbrace>x : C\<rbrace> E') = \<lbrace>x : tsubst \<theta> C\<rbrace> (esubst \<theta> E')"
    using Extn by (intro esubst_ext) (simp_all add: valid_ext_iff)
  moreover have "valid_ext x (tsubst \<theta> A) (esubst \<theta> E')"
    using Extn.prems Extn.hyps(3) by (rule valid_ext_subst)
  ultimately show ?case
    using Extn.IH Extn.prems by (auto intro: typing.Extn)
qed

lemmas Proposition_5_3 = typing_subst

subsection \<open>Definition 5.4: principal typings\<close>

definition principal :: "envty \<Rightarrow> trm \<Rightarrow> ty \<Rightarrow> bool" where
  "principal E M A \<longleftrightarrow> E \<turnstile> M : A \<and>
    (\<forall>E' A'. E' \<turnstile> M : A' \<longrightarrow> (\<exists>\<theta>. valid_subst \<theta> \<and> esubst \<theta> E = E' \<and> tsubst \<theta> A = A'))"

lemmas Definition_5_4 = principal_def

text \<open>The example after Definition 5.4 (note F9): \<open>{x:\<gamma>}\<rho> \<turnstile> \<lambda>x.x : \<alpha> \<rightarrow> \<alpha>\<close> and
  \<open>{x:\<gamma>}{y:\<beta>}\<rho>' \<turnstile> \<lambda>x.x : \<alpha> \<rightarrow> \<alpha>\<close> are related by \<open>[\<rho> \<mapsto> {y:\<beta>}\<rho>']\<close>, which adds a binding.
  Under the rule Lam of part 2, \<open>\<lambda>x.x\<close> is typed only in environment types that bind \<open>x\<close>.  The
  conditions on the prohibited variables make the two typings and the substitution valid.  They
  imply \<open>x \<noteq> y\<close>.\<close>

lemma example_5_4:
  fixes x y :: var and \<alpha> \<beta> \<gamma> :: tvar and \<rho> \<rho>' :: evar
  assumes "x |\<in>| pvar \<rho>" and "y |\<notin>| pvar \<rho>"
    and "pvar \<rho> |\<subseteq>| pvar \<rho>'" and "y |\<in>| pvar \<rho>'"
  defines "\<theta> \<equiv> (TVar, (\<lambda>\<sigma>. Env fmempty \<sigma>)(\<rho> := \<lbrace>y : TVar \<beta>\<rbrace> (Env fmempty \<rho>')))"
  shows "\<lbrace>x : TVar \<gamma>\<rbrace> (Env fmempty \<rho>) \<turnstile> Lam x (Var x) : TVar \<alpha> \<rightarrow> TVar \<alpha>"
    and "\<lbrace>x : TVar \<gamma>\<rbrace> \<lbrace>y : TVar \<beta>\<rbrace> (Env fmempty \<rho>') \<turnstile> Lam x (Var x) : TVar \<alpha> \<rightarrow> TVar \<alpha>"
    and "valid_subst \<theta>"
    and "esubst \<theta> (\<lbrace>x : TVar \<gamma>\<rbrace> (Env fmempty \<rho>)) = \<lbrace>x : TVar \<gamma>\<rbrace> \<lbrace>y : TVar \<beta>\<rbrace> (Env fmempty \<rho>')"
    and "tsubst \<theta> (TVar \<alpha> \<rightarrow> TVar \<alpha>) = TVar \<alpha> \<rightarrow> TVar \<alpha>"
proof -
  have xy: "x \<noteq> y"
    using assms(1,2) by auto
  have x': "x |\<in>| pvar \<rho>'"
    using assms(1,3) by auto
  have v1: "valid_ext x (TVar \<delta>) (Env fmempty \<rho>)" for \<delta>
    using assms(1) by (simp add: valid_ext_iff)
  then have "\<lbrace>x : TVar \<alpha>\<rbrace> (Env fmempty \<rho>) \<turnstile> Var x : TVar \<alpha>"
    by (rule typing.Var)
  then show "\<lbrace>x : TVar \<gamma>\<rbrace> (Env fmempty \<rho>) \<turnstile> Lam x (Var x) : TVar \<alpha> \<rightarrow> TVar \<alpha>"
    using v1 by (rule typing.Lam)
  have v2: "valid_ext x (TVar \<delta>) (\<lbrace>y : TVar \<beta>\<rbrace> (Env fmempty \<rho>'))" for \<delta>
    using xy assms(4) x' by (simp add: valid_ext_iff)
  then have "\<lbrace>x : TVar \<alpha>\<rbrace> \<lbrace>y : TVar \<beta>\<rbrace> (Env fmempty \<rho>') \<turnstile> Var x : TVar \<alpha>"
    by (rule typing.Var)
  then show "\<lbrace>x : TVar \<gamma>\<rbrace> \<lbrace>y : TVar \<beta>\<rbrace> (Env fmempty \<rho>') \<turnstile> Lam x (Var x) : TVar \<alpha> \<rightarrow> TVar \<alpha>"
    using v2 by (rule typing.Lam)
  have "sdom \<theta> \<subseteq> {Inr \<rho>}"
    by (auto simp: sdom_def \<theta>_def split: if_splits)
  then have "finite (sdom \<theta>)"
    by (rule finite_subset) simp
  then show v\<theta>: "valid_subst \<theta>"
    using assms(2,3,4) by (auto simp: valid_subst_def \<theta>_def)
  have e0: "esubst \<theta> (Env fmempty \<rho>) = \<lbrace>y : TVar \<beta>\<rbrace> (Env fmempty \<rho>')"
    by (simp add: \<theta>_def)
  have "esubst \<theta> (\<lbrace>x : TVar \<gamma>\<rbrace> (Env fmempty \<rho>)) = \<lbrace>x : tsubst \<theta> (TVar \<gamma>)\<rbrace> (esubst \<theta> (Env fmempty \<rho>))"
    using v\<theta> assms(1) by (intro esubst_ext) simp_all
  also have "\<dots> = \<lbrace>x : TVar \<gamma>\<rbrace> \<lbrace>y : TVar \<beta>\<rbrace> (Env fmempty \<rho>')"
    unfolding e0 by (simp add: \<theta>_def)
  finally show "esubst \<theta> (\<lbrace>x : TVar \<gamma>\<rbrace> (Env fmempty \<rho>)) = \<lbrace>x : TVar \<gamma>\<rbrace> \<lbrace>y : TVar \<beta>\<rbrace> (Env fmempty \<rho>')" .
  show "tsubst \<theta> (TVar \<alpha> \<rightarrow> TVar \<alpha>) = TVar \<alpha> \<rightarrow> TVar \<alpha>"
    by (simp add: \<theta>_def)
qed

text \<open>A check that Definition 5.4 is not vacuous: \<open>\<rho> \<turnstile> id : \<rho>\<close> is a principal typing of \<open>id\<close>
  when \<open>\<rho>\<close> has no prohibited variables.  Every typing of \<open>id\<close> is \<open>E' \<turnstile> id : E'\<close>, and
  \<open>[\<rho> \<mapsto> E']\<close> is valid.\<close>

lemma principal_Id:
  assumes "pvar \<rho> = {||}"
  shows "principal (Env fmempty \<rho>) Id (TEnv (Env fmempty \<rho>))"
  unfolding principal_def
proof (intro conjI allI impI)
  show "Env fmempty \<rho> \<turnstile> Id : TEnv (Env fmempty \<rho>)"
    by (rule typing.Id) simp
next
  fix E' A'
  assume "E' \<turnstile> Id : A'"
  then have A': "A' = TEnv E'" and v: "valid_env E'"
    by (auto elim: typing_IdE)
  define \<theta> where "\<theta> = (TVar, (\<lambda>\<sigma>. Env fmempty \<sigma>)(\<rho> := E'))"
  have "sdom \<theta> \<subseteq> {Inr \<rho>}"
    by (auto simp: sdom_def \<theta>_def split: if_splits)
  then have "finite (sdom \<theta>)"
    by (rule finite_subset) simp
  then have "valid_subst \<theta>"
    using v assms by (auto simp: valid_subst_def \<theta>_def)
  moreover have "esubst \<theta> (Env fmempty \<rho>) = E'" and "tsubst \<theta> (TEnv (Env fmempty \<rho>)) = A'"
    using A' by (simp_all add: \<theta>_def)
  ultimately show "\<exists>\<theta>. valid_subst \<theta> \<and> esubst \<theta> (Env fmempty \<rho>) = E' \<and>
      tsubst \<theta> (TEnv (Env fmempty \<rho>)) = A'"
    by blast
qed

subsection \<open>Agreement of substitutions\<close>

text \<open>\<open>sagree \<theta> \<tau> V\<close>: \<open>\<theta>\<close> and \<open>\<tau>\<close> agree on the variables in \<open>V\<close>.  Substitutions that agree on
  the variables of a type give the same result.\<close>

definition sagree :: "subst \<Rightarrow> subst \<Rightarrow> (tvar + evar) set \<Rightarrow> bool" where
  "sagree \<theta> \<tau> V \<longleftrightarrow> (\<forall>\<alpha>. Inl \<alpha> \<in> V \<longrightarrow> fst \<theta> \<alpha> = fst \<tau> \<alpha>) \<and> (\<forall>\<rho>. Inr \<rho> \<in> V \<longrightarrow> snd \<theta> \<rho> = snd \<tau> \<rho>)"

lemma sagree_mono: "sagree \<theta> \<tau> V \<Longrightarrow> W \<subseteq> V \<Longrightarrow> sagree \<theta> \<tau> W"
  by (auto simp: sagree_def)

lemma sagree_sym: "sagree \<theta> \<tau> V \<Longrightarrow> sagree \<tau> \<theta> V"
  by (simp add: sagree_def)

lemma sagree_refl [simp]: "sagree \<theta> \<theta> V"
  by (simp add: sagree_def)

lemma sagree_trans: "sagree \<theta> \<tau> V \<Longrightarrow> sagree \<tau> \<sigma> V \<Longrightarrow> sagree \<theta> \<sigma> V"
  by (simp add: sagree_def)

lemma ftv_sub_ftv_env:
  assumes "A \<in> fmran' m"
  shows "ftv A \<subseteq> ftv_env (Env m \<rho>)"
proof -
  obtain x where "fmlookup m x = Some A"
    using assms by (auto simp: fmlookup_ran'_iff)
  then have "fmlookup (fmmap ftv m) x = Some (ftv A)"
    by simp
  then have "ftv A |\<in>| fmran (fmmap ftv m)"
    by (rule fmranI)
  then show ?thesis
    by auto
qed

lemma tsubst_cong: "sagree \<theta> \<tau> (ftv A) \<Longrightarrow> tsubst \<theta> A = tsubst \<tau> A"
  and esubst_cong: "sagree \<theta> \<tau> (ftv_env E) \<Longrightarrow> esubst \<theta> E = esubst \<tau> E"
proof (induction A and E)
  case (TVar \<alpha>)
  then show ?case
    by (simp add: sagree_def)
next
  case (TEnv E)
  then show ?case
    by simp
next
  case (TFun A B)
  then show ?case
    by (auto intro: sagree_mono)
next
  case (Env m \<rho>)
  have "fmmap (tsubst \<theta>) m = fmmap (tsubst \<tau>) m"
  proof (rule fmap.map_cong0)
    fix z
    assume z: "z \<in> fmran' m"
    have "ftv z \<subseteq> ftv_env (Env m \<rho>)"
      using z by (rule ftv_sub_ftv_env)
    then show "tsubst \<theta> z = tsubst \<tau> z"
      using Env.IH[OF z] Env.prems sagree_mono by blast
  qed
  moreover have "snd \<theta> \<rho> = snd \<tau> \<rho>"
    using Env.prems by (simp add: sagree_def)
  ultimately show ?case
    by simp
qed

subsection \<open>Images of variables\<close>

text \<open>\<open>var_ty v\<close> is the variable \<open>v\<close> as a type, and \<open>vimg \<theta> v\<close> is its image \<open>v\<^sup>\<theta>\<close>.\<close>

definition var_ty :: "tvar + evar \<Rightarrow> ty" where
  "var_ty v = (case v of Inl \<alpha> \<Rightarrow> TVar \<alpha> | Inr \<rho> \<Rightarrow> TEnv (Env fmempty \<rho>))"

definition vimg :: "subst \<Rightarrow> tvar + evar \<Rightarrow> ty" where
  "vimg \<theta> v = (case v of Inl \<alpha> \<Rightarrow> fst \<theta> \<alpha> | Inr \<rho> \<Rightarrow> TEnv (snd \<theta> \<rho>))"

lemma var_ty_simps [simp]:
  "var_ty (Inl \<alpha>) = TVar \<alpha>"
  "var_ty (Inr \<rho>) = TEnv (Env fmempty \<rho>)"
  by (simp_all add: var_ty_def)

lemma vimg_simps [simp]:
  "vimg \<theta> (Inl \<alpha>) = fst \<theta> \<alpha>"
  "vimg \<theta> (Inr \<rho>) = TEnv (snd \<theta> \<rho>)"
  by (simp_all add: vimg_def)

lemma tsubst_var_ty [simp]: "tsubst \<theta> (var_ty v) = vimg \<theta> v"
  by (cases v) simp_all

lemma ftv_var_ty [simp]: "ftv (var_ty v) = {v}"
  by (cases v) simp_all

lemma var_ty_inject [simp]: "var_ty v = var_ty w \<longleftrightarrow> v = w"
  by (cases v; cases w) simp_all

lemma in_sdom_vimg: "v \<in> sdom \<theta> \<longleftrightarrow> vimg \<theta> v \<noteq> var_ty v"
  by (cases v) (simp_all add: in_sdom_iff)

lemma sagree_vimg: "sagree \<theta> \<tau> V \<longleftrightarrow> (\<forall>v \<in> V. vimg \<theta> v = vimg \<tau> v)"
proof
  assume *: "sagree \<theta> \<tau> V"
  show "\<forall>v \<in> V. vimg \<theta> v = vimg \<tau> v"
  proof
    fix v
    assume "v \<in> V"
    then show "vimg \<theta> v = vimg \<tau> v"
      using * by (cases v) (simp_all add: sagree_def)
  qed
next
  assume *: "\<forall>v \<in> V. vimg \<theta> v = vimg \<tau> v"
  show "sagree \<theta> \<tau> V"
    unfolding sagree_def
  proof (intro conjI allI impI)
    fix \<alpha>
    assume "Inl \<alpha> \<in> V"
    then show "fst \<theta> \<alpha> = fst \<tau> \<alpha>"
      using * by fastforce
  next
    fix \<rho>
    assume "Inr \<rho> \<in> V"
    then show "snd \<theta> \<rho> = snd \<tau> \<rho>"
      using * by fastforce
  qed
qed

lemma subst_eqI: "(\<And>v. vimg \<theta> v = vimg \<tau> v) \<Longrightarrow> \<theta> = \<tau>"
proof -
  assume *: "\<And>v. vimg \<theta> v = vimg \<tau> v"
  have "fst \<theta> = fst \<tau>"
  proof
    fix \<alpha>
    show "fst \<theta> \<alpha> = fst \<tau> \<alpha>"
      using *[of "Inl \<alpha>"] by simp
  qed
  moreover have "snd \<theta> = snd \<tau>"
  proof
    fix \<rho>
    show "snd \<theta> \<rho> = snd \<tau> \<rho>"
      using *[of "Inr \<rho>"] by simp
  qed
  ultimately show "\<theta> = \<tau>"
    by (simp add: prod_eq_iff)
qed

lemma vimg_id_subst [simp]: "vimg id_subst v = var_ty v"
  by (cases v) (simp_all add: id_subst_def)

lemma sagree_id_subst_iff: "sagree \<theta> id_subst V \<longleftrightarrow> sdom \<theta> \<inter> V = {}"
  by (auto simp: sagree_vimg in_sdom_vimg)

lemma tsubst_idle: "sdom \<theta> \<inter> ftv A = {} \<Longrightarrow> tsubst \<theta> A = A"
  using tsubst_cong[of \<theta> id_subst A] by (simp add: sagree_id_subst_iff)

lemma esubst_idle: "sdom \<theta> \<inter> ftv_env E = {} \<Longrightarrow> esubst \<theta> E = E"
  using esubst_cong[of \<theta> id_subst E] by (simp add: sagree_id_subst_iff)

subsection \<open>Variables and lengths of substituted types\<close>

lemma ftv_env_iff:
  "v \<in> ftv_env (Env m \<rho>) \<longleftrightarrow> v = Inr \<rho> \<or> (\<exists>x A. fmlookup m x = Some A \<and> v \<in> ftv A)"
  by (auto simp flip: fmran'_alt_def simp: fmlookup_ran'_iff intro: fmran'I)

lemma ftv_tsubst: "ftv (tsubst \<theta> A) \<subseteq> (\<Union>v \<in> ftv A. ftv (vimg \<theta> v))"
  and ftv_esubst: "ftv_env (esubst \<theta> E) \<subseteq> (\<Union>v \<in> ftv_env E. ftv (vimg \<theta> v))"
proof (induction A and E)
  case (TVar \<alpha>)
  then show ?case
    by simp
next
  case (TEnv E)
  then show ?case
    by simp
next
  case (TFun A B)
  then show ?case
    by auto
next
  case (Env m \<rho>)
  obtain n \<tau> where th: "snd \<theta> \<rho> = Env n \<tau>"
    by (cases "snd \<theta> \<rho>")
  have \<rho>in: "Inr \<rho> \<in> ftv_env (Env m \<rho>)"
    by simp
  show ?case
  proof
    fix w
    assume w: "w \<in> ftv_env (esubst \<theta> (Env m \<rho>))"
    have "w \<in> ftv_env (Env (fmmap (tsubst \<theta>) m ++\<^sub>f n) \<tau>)"
      using w th by simp
    then consider "w = Inr \<tau>"
      | x T where "fmlookup (fmmap (tsubst \<theta>) m ++\<^sub>f n) x = Some T" and "w \<in> ftv T"
      unfolding ftv_env_iff by blast
    then show "w \<in> (\<Union>v \<in> ftv_env (Env m \<rho>). ftv (vimg \<theta> v))"
    proof cases
      case 1
      then have "w \<in> ftv (vimg \<theta> (Inr \<rho>))"
        using th by simp
      then show ?thesis
        using \<rho>in by blast
    next
      case (2 x T)
      show ?thesis
      proof (cases "x |\<in>| fmdom n")
        case True
        then have "fmlookup n x = Some T"
          using 2(1) by simp
        then have "w \<in> ftv_env (Env n \<tau>)"
          unfolding ftv_env_iff using 2(2) by blast
        then have "w \<in> ftv (vimg \<theta> (Inr \<rho>))"
          using th by simp
        then show ?thesis
          using \<rho>in by blast
      next
        case False
        then obtain A where A: "fmlookup m x = Some A" and T: "T = tsubst \<theta> A"
          using 2(1) by auto
        have "A \<in> fmran' m"
          using A by (auto simp: fmlookup_ran'_iff)
        then have "w \<in> (\<Union>v \<in> ftv A. ftv (vimg \<theta> v))"
          using Env.IH 2(2) T by blast
        moreover have "ftv A \<subseteq> ftv_env (Env m \<rho>)"
          using \<open>A \<in> fmran' m\<close> by (rule ftv_sub_ftv_env)
        ultimately show ?thesis
          by blast
      qed
    qed
  qed
qed

lemma env_length_ge2: "2 \<le> env_length E"
  by (cases E) simp

lemma ty_length_pos: "0 < ty_length A"
proof (cases A)
  case (TEnv E)
  then show ?thesis
    using env_length_ge2[of E] by simp
qed simp_all

lemma elookup_length_less:
  assumes "elookup E x = Some A"
  shows "ty_length A < env_length E"
proof (cases E)
  case (Env m \<rho>)
  then have x: "x \<in> fset (fmdom m)" and A: "fmlookup m x = Some A"
    using assms by (auto intro: fmdomI)
  have "ty_length A = the (fmlookup (fmmap ty_length m) x)"
    using A by simp
  also have "\<dots> \<le> (\<Sum>y \<in> fset (fmdom m). the (fmlookup (fmmap ty_length m) y))"
    using x by (intro member_le_sum) simp_all
  finally show ?thesis
    using Env by simp
qed

text \<open>For a valid substitution and a valid environment type, the bindings of \<open>E\<close> are not
  shadowed by those of \<open>\<rho>\<^sup>\<theta>\<close>.\<close>

lemma elookup_esubst_valid:
  assumes "valid_subst \<theta>" and "valid_env E" and "elookup E x = Some A"
  shows "elookup (esubst \<theta> E) x = Some (tsubst \<theta> A)"
proof -
  have "x |\<in>| edom E"
    using assms(3) by (cases E) (auto intro: fmdomI)
  then have "x |\<notin>| edom (snd \<theta> (erow E))"
    using esubst_disjoint[OF assms(1,2)] by auto
  then show ?thesis
    using assms(3) by (simp add: elookup_esubst)
qed

lemma env_length_esubst_row: "env_length (snd \<theta> (erow E)) \<le> env_length (esubst \<theta> E)"
proof (cases E)
  case (Env m \<rho>)
  obtain n \<tau> where th: "snd \<theta> \<rho> = Env n \<tau>"
    by (cases "snd \<theta> \<rho>")
  let ?M = "fmmap (tsubst \<theta>) m ++\<^sub>f n"
  let ?f = "\<lambda>y. the (fmlookup (fmmap ty_length ?M) y)"
  have "(\<Sum>y \<in> fset (fmdom n). the (fmlookup (fmmap ty_length n) y)) = (\<Sum>y \<in> fset (fmdom n). ?f y)"
    by (rule sum.cong) auto
  also have "\<dots> \<le> (\<Sum>y \<in> fset (fmdom ?M). ?f y)"
    by (rule sum_mono2) auto
  finally show ?thesis
    using Env th by simp
qed

lemma length_vimg_le:
  "valid_subst \<theta> \<Longrightarrow> valid_ty A \<Longrightarrow> v \<in> ftv A \<Longrightarrow> ty_length (vimg \<theta> v) \<le> ty_length (tsubst \<theta> A)"
  and length_vimg_le_env:
  "valid_subst \<theta> \<Longrightarrow> valid_env E \<Longrightarrow> v \<in> ftv_env E \<Longrightarrow> ty_length (vimg \<theta> v) \<le> env_length (esubst \<theta> E)"
proof (induction A and E)
  case (TVar \<alpha>)
  then show ?case
    by simp
next
  case (TEnv E)
  then show ?case
    by simp
next
  case (TFun A B)
  then have "ty_length (vimg \<theta> v) \<le> ty_length (tsubst \<theta> A) \<or> ty_length (vimg \<theta> v) \<le> ty_length (tsubst \<theta> B)"
    by auto
  then show ?case
    by (elim disjE) simp_all
next
  case (Env m \<rho>)
  from Env.prems(3) consider "v = Inr \<rho>" | x A where "fmlookup m x = Some A" and "v \<in> ftv A"
    unfolding ftv_env_iff by blast
  then show ?case
  proof cases
    case 1
    then show ?thesis
      using env_length_esubst_row[of \<theta> "Env m \<rho>"] by simp
  next
    case (2 x A)
    have "A \<in> fmran' m"
      using 2(1) by (auto simp: fmlookup_ran'_iff)
    moreover have "valid_ty A"
      using Env.prems(2) 2(1) by auto
    ultimately have "ty_length (vimg \<theta> v) \<le> ty_length (tsubst \<theta> A)"
      using Env.IH Env.prems(1) 2(2) by blast
    also have "\<dots> < env_length (esubst \<theta> (Env m \<rho>))"
      using elookup_esubst_valid[OF Env.prems(1,2), of x A] 2(1)
      by (intro elookup_length_less) simp
    finally show ?thesis
      by simp
  qed
qed

lemma length_tvar_less:
  assumes "valid_subst \<theta>" and "valid_ty A" and "Inl \<alpha> \<in> ftv A" and "A \<noteq> TVar \<alpha>"
  shows "ty_length (fst \<theta> \<alpha>) < ty_length (tsubst \<theta> A)"
proof (cases A)
  case (TVar \<beta>)
  then show ?thesis
    using assms(3,4) by simp
next
  case (TFun B C)
  then have "ty_length (vimg \<theta> (Inl \<alpha>)) \<le> ty_length (tsubst \<theta> B) \<or>
      ty_length (vimg \<theta> (Inl \<alpha>)) \<le> ty_length (tsubst \<theta> C)"
    using assms length_vimg_le[OF assms(1), of B "Inl \<alpha>"] length_vimg_le[OF assms(1), of C "Inl \<alpha>"]
    by auto
  then show ?thesis
    using TFun by (elim disjE) simp_all
next
  case (TEnv E)
  obtain m \<rho> where E: "E = Env m \<rho>"
    by (cases E)
  from assms(3) obtain x B where B: "fmlookup m x = Some B" and \<alpha>B: "Inl \<alpha> \<in> ftv B"
    unfolding TEnv E ftv.simps ftv_env_iff by blast
  have vE: "valid_env (Env m \<rho>)"
    using assms(2) TEnv E by simp
  then have "valid_ty B"
    using B by auto
  have "ty_length (vimg \<theta> (Inl \<alpha>)) \<le> ty_length (tsubst \<theta> B)"
    using length_vimg_le[OF assms(1) \<open>valid_ty B\<close> \<alpha>B] .
  also have "\<dots> < env_length (esubst \<theta> (Env m \<rho>))"
    using elookup_esubst_valid[OF assms(1) vE, of x B] B
    by (intro elookup_length_less) simp
  finally show ?thesis
    using TEnv E by simp
qed

subsection \<open>Substitutions for one variable\<close>

text \<open>\<open>tsingle \<alpha> A\<close> is \<open>[\<alpha> \<mapsto> A]\<close> and \<open>esingle \<rho> E\<close> is \<open>[\<rho> \<mapsto> E]\<close>.\<close>

definition tsingle :: "tvar \<Rightarrow> ty \<Rightarrow> subst" where
  "tsingle \<alpha> A = (TVar(\<alpha> := A), \<lambda>\<rho>. Env fmempty \<rho>)"

definition esingle :: "evar \<Rightarrow> envty \<Rightarrow> subst" where
  "esingle \<rho> E = (TVar, (\<lambda>\<sigma>. Env fmempty \<sigma>)(\<rho> := E))"

lemma sdom_tsingle: "sdom (tsingle \<alpha> A) \<subseteq> {Inl \<alpha>}"
  by (auto simp: sdom_def tsingle_def split: if_splits)

lemma sdom_esingle: "sdom (esingle \<rho> E) \<subseteq> {Inr \<rho>}"
  by (auto simp: sdom_def esingle_def split: if_splits)

lemma valid_tsingle_iff: "valid_subst (tsingle \<alpha> A) \<longleftrightarrow> valid_ty A"
proof
  assume "valid_subst (tsingle \<alpha> A)"
  then show "valid_ty A"
    using valid_substD(1)[of "tsingle \<alpha> A" \<alpha>] by (simp add: tsingle_def)
next
  assume "valid_ty A"
  moreover have "finite (sdom (tsingle \<alpha> A))"
    using sdom_tsingle by (rule finite_subset) simp
  ultimately show "valid_subst (tsingle \<alpha> A)"
    by (auto simp: valid_subst_def tsingle_def)
qed

lemma valid_esingle_iff:
  "valid_subst (esingle \<rho> E) \<longleftrightarrow> valid_env E \<and> edom E |\<inter>| pvar \<rho> = {||} \<and> pvar \<rho> |\<subseteq>| pvar (erow E)"
proof
  assume "valid_subst (esingle \<rho> E)"
  then show "valid_env E \<and> edom E |\<inter>| pvar \<rho> = {||} \<and> pvar \<rho> |\<subseteq>| pvar (erow E)"
    using valid_substD(2-4)[of "esingle \<rho> E" \<rho>] by (simp add: esingle_def)
next
  assume *: "valid_env E \<and> edom E |\<inter>| pvar \<rho> = {||} \<and> pvar \<rho> |\<subseteq>| pvar (erow E)"
  have "finite (sdom (esingle \<rho> E))"
    using sdom_esingle by (rule finite_subset) simp
  then show "valid_subst (esingle \<rho> E)"
    using * by (auto simp: valid_subst_def esingle_def)
qed

lemma tsubst_tsingle_idle: "Inl \<alpha> \<notin> ftv A \<Longrightarrow> tsubst (tsingle \<alpha> B) A = A"
  using sdom_tsingle[of \<alpha> B] by (intro tsubst_idle) blast

lemma tsubst_esingle_idle: "Inr \<rho> \<notin> ftv A \<Longrightarrow> tsubst (esingle \<rho> E) A = A"
  using sdom_esingle[of \<rho> E] by (intro tsubst_idle) blast

lemma esubst_esingle_idle: "Inr \<rho> \<notin> ftv_env F \<Longrightarrow> esubst (esingle \<rho> E) F = F"
  using sdom_esingle[of \<rho> E] by (intro esubst_idle) blast

text \<open>The example in the text of Definition 2.1 (\<^verbatim>\<open>4-1.md\<close>): \<open>{y:B}\<rho>'\<^sub>{\<^sub>x\<^sub>,\<^sub>y\<^sub>,\<^sub>z\<^sub>}\<close> can be substituted
  for \<open>\<rho>\<^sub>{\<^sub>x\<^sub>,\<^sub>z\<^sub>}\<close> in \<open>{x:A}\<rho>\<^sub>{\<^sub>x\<^sub>,\<^sub>z\<^sub>}\<close>, which yields \<open>{x:A}{y:B}\<rho>'\<^sub>{\<^sub>x\<^sub>,\<^sub>y\<^sub>,\<^sub>z\<^sub>}\<close>, and
  \<open>{y:B}\<rho>'\<^sub>{\<^sub>x\<^sub>,\<^sub>y\<^sub>}\<close> cannot be substituted for \<open>\<rho>\<^sub>{\<^sub>x\<^sub>,\<^sub>y\<^sub>}\<close>, because \<open>y\<close> is a prohibited
  variable of \<open>\<rho>\<^sub>{\<^sub>x\<^sub>,\<^sub>y\<^sub>}\<close>.  The substitutions are those of Definition 5.1.  The first part
  assumes that \<open>\<rho>\<^sub>{\<^sub>x\<^sub>,\<^sub>z\<^sub>}\<close> does not occur in \<open>A\<close>, which the text leaves implicit.\<close>

lemma example_2_1_subst:
  fixes x y z :: var and A B :: ty and n n' :: nat
  assumes "x \<noteq> y" and "y \<noteq> z" and "x \<noteq> z" and "valid_ty B"
    and "Inr (EVar {|x, z|} n) \<notin> ftv A"
  shows "valid_subst (esingle (EVar {|x, z|} n) (\<lbrace>y : B\<rbrace> (Env fmempty (EVar {|x, y, z|} n'))))"
    and "esubst (esingle (EVar {|x, z|} n) (\<lbrace>y : B\<rbrace> (Env fmempty (EVar {|x, y, z|} n'))))
        (\<lbrace>x : A\<rbrace> (Env fmempty (EVar {|x, z|} n)))
      = \<lbrace>x : A\<rbrace> (\<lbrace>y : B\<rbrace> (Env fmempty (EVar {|x, y, z|} n')))"
    and "\<not> valid_subst (esingle (EVar {|x, y|} n) (\<lbrace>y : B\<rbrace> (Env fmempty (EVar {|x, y|} n'))))"
proof -
  let ?\<theta> = "esingle (EVar {|x, z|} n) (\<lbrace>y : B\<rbrace> (Env fmempty (EVar {|x, y, z|} n')))"
  show v: "valid_subst ?\<theta>"
    using assms(1-4) by (auto simp: valid_esingle_iff)
  have "esubst ?\<theta> (\<lbrace>x : A\<rbrace> (Env fmempty (EVar {|x, z|} n)))
      = \<lbrace>x : tsubst ?\<theta> A\<rbrace> (esubst ?\<theta> (Env fmempty (EVar {|x, z|} n)))"
    using v by (intro esubst_ext) simp_all
  also have "\<dots> = \<lbrace>x : A\<rbrace> (\<lbrace>y : B\<rbrace> (Env fmempty (EVar {|x, y, z|} n')))"
  proof -
    have "tsubst ?\<theta> A = A"
      using assms(5) by (rule tsubst_esingle_idle)
    moreover have "esubst ?\<theta> (Env fmempty (EVar {|x, z|} n)) = \<lbrace>y : B\<rbrace> (Env fmempty (EVar {|x, y, z|} n'))"
      by (simp add: esingle_def)
    ultimately show ?thesis
      by simp
  qed
  finally show "esubst ?\<theta> (\<lbrace>x : A\<rbrace> (Env fmempty (EVar {|x, z|} n)))
      = \<lbrace>x : A\<rbrace> (\<lbrace>y : B\<rbrace> (Env fmempty (EVar {|x, y, z|} n')))" .
  show "\<not> valid_subst (esingle (EVar {|x, y|} n) (\<lbrace>y : B\<rbrace> (Env fmempty (EVar {|x, y|} n'))))"
    by (simp add: valid_esingle_iff)
qed

text \<open>The remark after Proposition 5.2: without the side conditions of Definition 5.1, one
  could admit \<open>[\<rho> \<mapsto> {x:\<alpha>}\<rho>'']\<close>, which would produce the illegal \<open>{x:\<beta>}{x:\<alpha>}\<rho>''\<close> from
  \<open>{x:\<beta>}\<rho>\<close>.  Since \<open>{x:\<beta>}\<rho>\<close> is valid, \<open>x \<in> PVar(\<rho>)\<close>.  If \<open>x \<in> PVar(\<rho>'')\<close> and
  \<open>PVar(\<rho>) \<subseteq> PVar(\<rho>'')\<close>, the image \<open>{x:\<alpha>}\<rho>''\<close> is an environment type and satisfies the second
  and third conditions, but not the first, so the substitution is not valid.  (With finite
  maps, \<open>esubst\<close> would not produce \<open>{x:\<beta>}{x:\<alpha>}\<rho>''\<close> but drop the binding \<open>x:\<beta>\<close>; the
  failure then shows in \<open>esubst_disjoint\<close>.)\<close>

lemma example_5_2:
  assumes "valid_env (\<lbrace>x : TVar \<beta>\<rbrace> (Env fmempty \<rho>))"
    and "x |\<in>| pvar \<rho>''" and "pvar \<rho> |\<subseteq>| pvar \<rho>''"
  shows "valid_env (\<lbrace>x : TVar \<alpha>\<rbrace> (Env fmempty \<rho>''))"
    and "pvar \<rho> |\<subseteq>| pvar (erow (\<lbrace>x : TVar \<alpha>\<rbrace> (Env fmempty \<rho>'')))"
    and "edom (\<lbrace>x : TVar \<alpha>\<rbrace> (Env fmempty \<rho>'')) |\<inter>| pvar \<rho> \<noteq> {||}"
    and "\<not> valid_subst (esingle \<rho> (\<lbrace>x : TVar \<alpha>\<rbrace> (Env fmempty \<rho>'')))"
proof -
  have x: "x |\<in>| pvar \<rho>"
    using assms(1) by simp
  show "valid_env (\<lbrace>x : TVar \<alpha>\<rbrace> (Env fmempty \<rho>''))"
    using assms(2) by simp
  show "pvar \<rho> |\<subseteq>| pvar (erow (\<lbrace>x : TVar \<alpha>\<rbrace> (Env fmempty \<rho>'')))"
    using assms(3) by simp
  show *: "edom (\<lbrace>x : TVar \<alpha>\<rbrace> (Env fmempty \<rho>'')) |\<inter>| pvar \<rho> \<noteq> {||}"
    using x by auto
  show "\<not> valid_subst (esingle \<rho> (\<lbrace>x : TVar \<alpha>\<rbrace> (Env fmempty \<rho>'')))"
    using * by (simp only: valid_esingle_iff) blast
qed

subsection \<open>Definition 5.5: restriction and extension\<close>

text \<open>\<open>srestrict \<theta> V\<close> is \<open>\<theta>|\<^sub>V\<close>: it agrees with \<open>\<theta>\<close> on \<open>V\<close> and is the identity outside \<open>V\<close>.
  \<open>sextends \<tau> \<theta>\<close> says that \<open>\<tau>\<close> is an extension of \<open>\<theta>\<close>.\<close>

definition srestrict :: "subst \<Rightarrow> (tvar + evar) set \<Rightarrow> subst" where
  "srestrict \<theta> V =
    (\<lambda>\<alpha>. if Inl \<alpha> \<in> V then fst \<theta> \<alpha> else TVar \<alpha>, \<lambda>\<rho>. if Inr \<rho> \<in> V then snd \<theta> \<rho> else Env fmempty \<rho>)"

definition sextends :: "subst \<Rightarrow> subst \<Rightarrow> bool" where
  "sextends \<tau> \<theta> \<longleftrightarrow> \<theta> = srestrict \<tau> (sdom \<theta>)"

lemmas Definition_5_5 = srestrict_def sextends_def

lemma sagree_srestrict: "sagree (srestrict \<theta> V) \<theta> V"
  by (simp add: sagree_def srestrict_def)

lemma sdom_srestrict: "sdom (srestrict \<theta> V) = sdom \<theta> \<inter> V"
  by (auto simp: sdom_def srestrict_def split: if_splits)

lemma srestrict_sdom [simp]: "srestrict \<theta> (sdom \<theta>) = \<theta>"
  by (cases \<theta>) (auto simp: srestrict_def sdom_def fun_eq_iff)

lemma srestrict_eqI:
  assumes "sagree \<tau> \<theta> V" and "sdom \<theta> \<subseteq> V"
  shows "srestrict \<tau> V = \<theta>"
proof -
  have "fst \<theta> \<alpha> = TVar \<alpha>" if "Inl \<alpha> \<notin> V" for \<alpha>
    using that assms(2) by (auto simp: sdom_def)
  moreover have "snd \<theta> \<rho> = Env fmempty \<rho>" if "Inr \<rho> \<notin> V" for \<rho>
    using that assms(2) by (auto simp: sdom_def)
  ultimately show ?thesis
    using assms(1) by (cases \<theta>) (auto simp: srestrict_def sagree_def fun_eq_iff)
qed

lemma sextends_if_sagree: "sagree \<tau> \<theta> V \<Longrightarrow> sdom \<theta> \<subseteq> V \<Longrightarrow> sextends \<tau> \<theta>"
  unfolding sextends_def
  by (rule srestrict_eqI[symmetric]) (auto intro: sagree_mono)

subsection \<open>Proposition 5.5.1: composition and restriction\<close>

text \<open>\<open>\<theta> \<circ>\<^sub>s \<tau>\<close> is the composite \<open>\<theta>\<tau>\<close> of Proposition 5.5.1, which applies \<open>\<theta>\<close> first:
  \<open>v\<^sup>\<theta>\<^sup>\<tau> = (v\<^sup>\<theta>)\<^sup>\<tau>\<close> (\<open>vimg_scomp\<close>).  Section 6.3 writes substitutions postfix.\<close>

definition scomp :: "subst \<Rightarrow> subst \<Rightarrow> subst" (infixl "\<circ>\<^sub>s" 55) where
  "\<theta> \<circ>\<^sub>s \<tau> = (\<lambda>\<alpha>. tsubst \<tau> (fst \<theta> \<alpha>), \<lambda>\<rho>. esubst \<tau> (snd \<theta> \<rho>))"

lemma tsubst_scomp: "tsubst (\<theta> \<circ>\<^sub>s \<tau>) A = tsubst \<tau> (tsubst \<theta> A)"
  and esubst_scomp: "esubst (\<theta> \<circ>\<^sub>s \<tau>) E = esubst \<tau> (esubst \<theta> E)"
proof (induction A and E)
  case (TVar \<alpha>)
  then show ?case
    by (simp add: scomp_def)
next
  case (TEnv E)
  then show ?case
    by simp
next
  case (TFun A B)
  then show ?case
    by simp
next
  case (Env m \<rho>)
  have "fmmap (tsubst (\<theta> \<circ>\<^sub>s \<tau>)) m = fmmap (tsubst \<tau>) (fmmap (tsubst \<theta>) m)"
    unfolding fmap.map_comp by (rule fmap.map_cong0) (simp add: Env.IH)
  then show ?case
    by (simp add: scomp_def ebinds_esubst)
qed

lemma vimg_scomp [simp]: "vimg (\<theta> \<circ>\<^sub>s \<tau>) v = tsubst \<tau> (vimg \<theta> v)"
  by (cases v) (simp_all add: scomp_def)

lemma vimg_srestrict: "vimg (srestrict \<theta> V) v = (if v \<in> V then vimg \<theta> v else var_ty v)"
  by (cases v) (simp_all add: srestrict_def)

lemma sdom_scomp: "sdom (\<theta> \<circ>\<^sub>s \<tau>) \<subseteq> sdom \<theta> \<union> sdom \<tau>"
proof
  fix v
  assume v: "v \<in> sdom (\<theta> \<circ>\<^sub>s \<tau>)"
  show "v \<in> sdom \<theta> \<union> sdom \<tau>"
  proof (cases v)
    case (Inl \<alpha>)
    then show ?thesis
      using v by (auto simp: sdom_def scomp_def)
  next
    case (Inr \<rho>)
    then show ?thesis
      using v by (auto simp: sdom_def scomp_def)
  qed
qed

lemma valid_scomp:
  assumes "valid_subst \<theta>" and "valid_subst \<tau>"
  shows "valid_subst (\<theta> \<circ>\<^sub>s \<tau>)"
proof -
  have "valid_ty (fst (\<theta> \<circ>\<^sub>s \<tau>) \<alpha>)" for \<alpha>
    using assms by (simp add: scomp_def valid_tsubst valid_substD)
  moreover have "valid_env (snd (\<theta> \<circ>\<^sub>s \<tau>) \<rho>) \<and> edom (snd (\<theta> \<circ>\<^sub>s \<tau>) \<rho>) |\<inter>| pvar \<rho> = {||} \<and>
      pvar \<rho> |\<subseteq>| pvar (erow (snd (\<theta> \<circ>\<^sub>s \<tau>) \<rho>))" for \<rho>
  proof -
    let ?\<rho>1 = "erow (snd \<theta> \<rho>)"
    have d1: "edom (snd \<theta> \<rho>) |\<inter>| pvar \<rho> = {||}" and p1: "pvar \<rho> |\<subseteq>| pvar ?\<rho>1"
      using assms(1) by (simp_all add: valid_substD)
    have d2: "edom (snd \<tau> ?\<rho>1) |\<inter>| pvar ?\<rho>1 = {||}" and p2: "pvar ?\<rho>1 |\<subseteq>| pvar (erow (snd \<tau> ?\<rho>1))"
      using assms(2) by (simp_all add: valid_substD)
    have "valid_env (esubst \<tau> (snd \<theta> \<rho>))"
      using assms by (simp add: valid_esubst valid_substD)
    moreover have "edom (esubst \<tau> (snd \<theta> \<rho>)) |\<inter>| pvar \<rho> = {||}"
      using d1 d2 p1 by (auto simp: edom_esubst)
    moreover have "pvar \<rho> |\<subseteq>| pvar (erow (esubst \<tau> (snd \<theta> \<rho>)))"
      using p1 p2 by auto
    ultimately show ?thesis
      by (simp add: scomp_def)
  qed
  moreover have "finite (sdom (\<theta> \<circ>\<^sub>s \<tau>))"
    using sdom_scomp[of \<theta> \<tau>] assms by (auto intro: finite_subset simp: valid_substD)
  ultimately show ?thesis
    by (simp add: valid_subst_def)
qed

lemma valid_srestrict:
  assumes "valid_subst \<theta>"
  shows "valid_subst (srestrict \<theta> V)"
proof -
  have "finite (sdom (srestrict \<theta> V))"
    using assms by (simp add: sdom_srestrict valid_substD)
  then show ?thesis
    using assms by (auto simp: valid_subst_def srestrict_def)
qed

lemmas Proposition_5_5_1 = vimg_scomp valid_scomp tsubst_scomp esubst_scomp sdom_scomp valid_srestrict

end
