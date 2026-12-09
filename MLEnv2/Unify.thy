theory Unify
  imports Polytypes LambdaEnv2_Base.Unification
begin

section \<open>The unification algorithm unify (Section 5.1 and the Appendix)\<close>

text \<open>
  Definitions 23, 24 and 26--29, Theorems 3--5, Proposition 3 and the examples of
  \<^verbatim>\<open>md/5-1-revised.md\<close> (notes G28--G30) and \<^verbatim>\<open>md/appendix-revised.md\<close> (notes G41--G47).

  The type equations, the solved sets and the unification transformation are those of the
  base session (theory \<open>Unification\<close>, from the formalization of the previous paper [24]).
  The revisions G41--G46 make the transformation of the Appendix the revised one of [24].
  The only difference is the dual convention for fresh variables (decision 4 of
  \<^verbatim>\<open>PLAN.md\<close>): the finite set \<open>V\<close> of the type variables already used replaces the set \<open>\<V>\<close> of
  the fresh ones, and a fresh variable is taken outside \<open>V\<close> and added to it.  So the
  assumption of note G29 that the variables of \<open>\<V>\<close> do not occur in \<open>A\<close> or \<open>B\<close> becomes
  \<open>Ftv(A) \<union> Ftv(B) \<subseteq> V\<close>, and the assumption that \<open>\<V>\<close> contains infinitely many environment
  type variables for every finite set of prohibited variables holds for the complement of a
  finite set by \<open>pvar_inverse_infinite\<close>; \<open>fresh_evar\<close> gives one such variable outside \<open>V\<close>,
  which is all that rule EtypeEtype2 needs.  The output \<open>\<V>'\<close> becomes the
  used set \<open>V'\<close> after the run.  Here \<open>Ftv\<close> is the extended one (\<open>ftv\<close> of the base session,
  with the environment type variables).

  The algorithm is nondeterministic (decision 3): the transformation chooses the equation to
  transform and the fresh variable of EtypeEtype2, and the substitution read from a solved
  set chooses a solved variable in each equation (note G42).  \<open>unify A B V r\<close> says that
  \<open>r\<close> is a possible result of \<open>unify(A, B, V)\<close>.
\<close>

subsection \<open>Definition 23: unifiers and most general unifiers\<close>

text \<open>A unifier of \<open>A\<close> and \<open>B\<close> is a (valid) type substitution \<open>\<theta>\<close> with \<open>A\<theta> = B\<theta>\<close> (note G28),
  that is, a unifier of the set \<open>{A =\<^sup>? B}\<close> of the base session (\<open>ty_unifier_iff\<close>).  \<open>\<theta>\<close> is
  more general than \<open>\<tau>\<close> if \<open>\<tau> = \<theta>\<tau>'\<close> on \<open>Ftv(A) \<union> Ftv(B)\<close> for a type substitution \<open>\<tau>'\<close>
  (\<open>more_general_on\<close> of the base session).\<close>

definition ty_unifier :: "subst \<Rightarrow> ty \<Rightarrow> ty \<Rightarrow> bool" where
  "ty_unifier \<theta> A B \<longleftrightarrow> valid_subst \<theta> \<and> tsubst \<theta> A = tsubst \<theta> B"

definition ty_more_general :: "subst \<Rightarrow> subst \<Rightarrow> ty \<Rightarrow> ty \<Rightarrow> bool" where
  "ty_more_general \<theta> \<tau> A B \<longleftrightarrow> more_general_on \<theta> \<tau> (ftv A \<union> ftv B)"

definition ty_mgu :: "subst \<Rightarrow> ty \<Rightarrow> ty \<Rightarrow> bool" where
  "ty_mgu \<theta> A B \<longleftrightarrow> ty_unifier \<theta> A B \<and> (\<forall>\<tau>. ty_unifier \<tau> A B \<longrightarrow> ty_more_general \<theta> \<tau> A B)"

lemmas Definition_23 = ty_unifier_def ty_more_general_def ty_mgu_def

lemma ty_unifier_iff: "ty_unifier \<theta> A B \<longleftrightarrow> unifier \<theta> {|Upair A B|}"
  by (auto simp: ty_unifier_def)

subsection \<open>Definitions 26--28: type equations, solved sets and the transformation\<close>

text \<open>Definition 26: a type equation \<open>A =\<^sup>? B\<close> is the unordered pair \<open>Upair A B\<close> (type \<open>teq\<close>),
  and a set of type equations is a finite set of them (type \<open>teqs\<close>; note G41).  Definition 27
  is \<open>solved_in\<close>, \<open>eq_solved\<close>, \<open>solved\<close> and \<open>represents\<close> of the base session (note G42), and
  Definition 28 is the transformation \<open>(\<E>, V) \<Rrightarrow>\<^sub>u (\<E>', V')\<close> (notes G43--G46).\<close>

lemmas Definition_27 = Definition_5_9
lemmas Definition_28 = Definition_5_10

text \<open>Rule EtypeEtype0 of the Appendix, and the remark that EtypeEtype2 is a composition of
  EtypeEtype0 and EvarEtype up to one trivial equation (note G46), are \<open>etype0\<close>,
  \<open>evar_etype\<close> and \<open>Lemma_5_11\<close> of the base session; \<open>Lemma_5_11_counterexample\<close> shows
  that the trivial equation cannot be dropped.  They are not used below.\<close>

text \<open>A solved set of type equations cannot be transformed: every rule either needs an
  unsolved equation, or transforms an equation that is never solved.\<close>

lemma solved_normal:
  assumes "solved \<E>"
  shows "normal (\<Rrightarrow>\<^sub>u) (\<E>, V)"
proof (rule normalI)
  fix S
  have sol: "eq_solved \<E> e" if "e |\<in>| \<E>" for e
    using assms that by (simp add: solved_def)
  have no_var: False if "e |\<in>| \<E>" and "\<And>v. var_ty v \<notin> set_uprod e" for e
  proof -
    from sol[OF that(1)] obtain v T where "e = Upair (var_ty v) T" by (auto simp: eq_solved_def)
    with that(2)[of v] show False by simp
  qed
  have triv: False if "Upair T T |\<in>| \<E>" for T
  proof -
    from sol[OF that] obtain v T' where e: "Upair T T = Upair (var_ty v) T'" and s: "solved_in \<E> v T'"
      by (auto simp: eq_solved_def)
    from e have "T = var_ty v" and "T' = var_ty v" by auto
    moreover have "v \<notin> ftv T'" using s by (simp add: solved_in_def)
    ultimately show False by (cases v) simp_all
  qed
  show "\<not> (\<E>, V) \<Rrightarrow>\<^sub>u S"
  proof
    assume "(\<E>, V) \<Rrightarrow>\<^sub>u S"
    then show False
    proof cases
      case (TvarTvar e \<alpha> \<E>')
      then show False using triv[of "TVar \<alpha>"] by simp
    next
      case (TvarType e \<alpha> A \<E>')
      then show False using sol[of e] by simp
    next
      case (FunFun e A B C D \<E>')
      then show False using no_var[of e] by auto
    next
      case (EvarEvar e \<rho> \<E>')
      then show False using triv[of "TEnv (Env fmempty \<rho>)"] by simp
    next
      case (EvarEtype e \<rho> E \<E>')
      then show False using sol[of e] by simp
    next
      case (EtypeEtype1 e m \<rho> m' \<E>')
      from EtypeEtype1 have "e |\<in>| \<E>" by simp
      from sol[OF this] obtain v T where e: "e = Upair (var_ty v) T" and s: "solved_in \<E> v T"
        by (auto simp: eq_solved_def)
      have vT: "v \<notin> ftv T" using s by (simp add: solved_in_def)
      from e EtypeEtype1 have "Upair (TEnv (Env m \<rho>)) (TEnv (Env m' \<rho>)) = Upair (var_ty v) T" by simp
      then have "(var_ty v = TEnv (Env m \<rho>) \<and> T = TEnv (Env m' \<rho>)) \<or>
          (var_ty v = TEnv (Env m' \<rho>) \<and> T = TEnv (Env m \<rho>))"
        by auto
      then show False using vT by (auto simp: var_ty_eq_TEnv)
    next
      case (EtypeEtype2 e m \<rho> m' \<rho>' \<E>' \<rho>'')
      then show False using sol[of e] by simp
    qed
  qed
qed

subsection \<open>Definitions 24 and 29: the algorithm unify\<close>

text \<open>Definition 24 gives the type of the algorithm: \<open>unify A B V r\<close> has a result \<open>r\<close> that is
  \<open>Some (\<theta>, V')\<close> for an output \<open>(\<theta>, V')\<close> and \<open>None\<close> for failure.  Definition 29 is its
  definition: the transformation is applied to \<open>({A =\<^sup>? B}, V)\<close> until it becomes impossible
  (note G47), that is, up to a normal form \<open>(\<E>', V')\<close>; if \<open>\<E>'\<close> is solved, the result is a
  substitution \<open>\<theta>\<close> that \<open>\<E>'\<close> represents together with \<open>V'\<close>, and otherwise failure.\<close>

definition unify :: "ty \<Rightarrow> ty \<Rightarrow> (tvar + evar) fset \<Rightarrow> (subst \<times> (tvar + evar) fset) option \<Rightarrow> bool" where
  "unify A B V r \<longleftrightarrow> (\<exists>\<E>' V'. ({|Upair A B|}, V) \<Rrightarrow>\<^sub>u\<^sup>* (\<E>', V') \<and> normal (\<Rrightarrow>\<^sub>u) (\<E>', V') \<and>
     (if solved \<E>' then \<exists>\<theta>. represents \<theta> \<E>' \<and> r = Some (\<theta>, V') else r = None))"

lemmas Definition_24 = unify_def
lemmas Definition_29 = unify_def

lemma unify_SomeE:
  assumes "unify A B V (Some (\<theta>, V'))"
  obtains \<E>' where "({|Upair A B|}, V) \<Rrightarrow>\<^sub>u\<^sup>* (\<E>', V')" and "normal (\<Rrightarrow>\<^sub>u) (\<E>', V')"
    and "solved \<E>'" and "represents \<theta> \<E>'"
proof -
  from assms obtain \<E>' V'' where steps: "({|Upair A B|}, V) \<Rrightarrow>\<^sub>u\<^sup>* (\<E>', V'')"
    and nf: "normal (\<Rrightarrow>\<^sub>u) (\<E>', V'')"
    and res: "if solved \<E>' then \<exists>\<theta>'. represents \<theta>' \<E>' \<and> Some (\<theta>, V') = Some (\<theta>', V'')
      else Some (\<theta>, V') = None"
    unfolding unify_def by blast
  from res have sol: "solved \<E>'" by (cases "solved \<E>'") simp_all
  with res obtain \<theta>' where r: "represents \<theta>' \<E>'" and eq: "Some (\<theta>, V') = Some (\<theta>', V'')" by auto
  from eq have "\<theta>' = \<theta>" and "V'' = V'" by simp_all
  with steps nf sol r show ?thesis by (intro that) simp_all
qed

lemma unifyI_Some:
  assumes steps: "({|Upair A B|}, V) \<Rrightarrow>\<^sub>u\<^sup>* (\<E>', V')" and nf: "normal (\<Rrightarrow>\<^sub>u) (\<E>', V')"
    and sol: "solved \<E>'" and rep: "represents \<theta> \<E>'"
  shows "unify A B V (Some (\<theta>, V'))"
  unfolding unify_def
proof (intro exI conjI)
  show "({|Upair A B|}, V) \<Rrightarrow>\<^sub>u\<^sup>* (\<E>', V')" by (rule steps)
  show "normal (\<Rrightarrow>\<^sub>u) (\<E>', V')" by (rule nf)
  show "if solved \<E>' then \<exists>\<theta>'. represents \<theta>' \<E>' \<and> Some (\<theta>, V') = Some (\<theta>', V')
      else Some (\<theta>, V') = None"
    using rep by (simp only: sol if_True) blast
qed

lemma unifyI_None:
  assumes steps: "({|Upair A B|}, V) \<Rrightarrow>\<^sub>u\<^sup>* (\<E>', V')" and nf: "normal (\<Rrightarrow>\<^sub>u) (\<E>', V')"
    and nsol: "\<not> solved \<E>'"
  shows "unify A B V None"
  unfolding unify_def
proof (intro exI conjI)
  show "({|Upair A B|}, V) \<Rrightarrow>\<^sub>u\<^sup>* (\<E>', V')" by (rule steps)
  show "normal (\<Rrightarrow>\<^sub>u) (\<E>', V')" by (rule nf)
  show "if solved \<E>' then \<exists>\<theta>. represents \<theta> \<E>' \<and> None = Some (\<theta>, V') else None = None"
    using nsol by simp
qed

lemma unify_normal_exists:
  assumes "({|Upair A B|}, V) \<Rrightarrow>\<^sub>u\<^sup>* (\<E>', V')" and "normal (\<Rrightarrow>\<^sub>u) (\<E>', V')"
  shows "\<exists>r. unify A B V r"
proof (cases "solved \<E>'")
  case True
  then obtain \<theta> where "represents \<theta> \<E>'" using represents_exists by blast
  with assms True have "unify A B V (Some (\<theta>, V'))" by (intro unifyI_Some)
  then show ?thesis by blast
next
  case False
  with assms have "unify A B V None" by (intro unifyI_None)
  then show ?thesis by blast
qed

subsection \<open>Theorem 3: termination\<close>

text \<open>Under the assumptions of note G29, every sequence of transformations from
  \<open>({A =\<^sup>? B}, V)\<close> is finite (Lemma 5.18 of the base session; with the revised rule
  EtypeEtype2, note G45), and so \<open>unify(A, B, V)\<close> has a result.\<close>

theorem Theorem_3:
  assumes "valid_ty A" and "valid_ty B" and "ftv A \<union> ftv B \<subseteq> fset V"
  shows "SN_at (\<Rrightarrow>\<^sub>u) ({|Upair A B|}, V)" and "\<exists>r. unify A B V r"
proof -
  have "uinv ({|Upair A B|}, V)" using assms by simp
  then show sn: "SN_at (\<Rrightarrow>\<^sub>u) ({|Upair A B|}, V)" by (rule Lemma_5_18)
  obtain S where steps: "({|Upair A B|}, V) \<Rrightarrow>\<^sub>u\<^sup>* S" and nf: "normal (\<Rrightarrow>\<^sub>u) S"
    using SN_at_normal_exists[OF sn] by blast
  obtain \<E>' V' where S: "S = (\<E>', V')" by (cases S)
  from steps nf have "({|Upair A B|}, V) \<Rrightarrow>\<^sub>u\<^sup>* (\<E>', V')" and "normal (\<Rrightarrow>\<^sub>u) (\<E>', V')"
    by (simp_all only: S)
  then show "\<exists>r. unify A B V r" by (rule unify_normal_exists)
qed

subsection \<open>Theorem 4: soundness\<close>

theorem Theorem_4:
  assumes "unify A B V (Some (\<theta>, V'))"
  shows "tsubst \<theta> A = tsubst \<theta> B" and "ty_unifier \<theta> A B"
proof -
  from assms obtain \<E>' where steps: "({|Upair A B|}, V) \<Rrightarrow>\<^sub>u\<^sup>* (\<E>', V')"
    and sol: "solved \<E>'" and r: "represents \<theta> \<E>'"
    by (rule unify_SomeE)
  have "unifier \<theta> {|Upair A B|}" using steps sol r by (rule Lemma_5_16)
  then show "ty_unifier \<theta> A B" by (simp add: ty_unifier_iff)
  then show "tsubst \<theta> A = tsubst \<theta> B" by (simp add: ty_unifier_def)
qed

subsection \<open>Theorem 5: completeness\<close>

text \<open>If \<open>A\<close> and \<open>B\<close> have a unifier \<open>\<tau>\<close>, every run of \<open>unify(A, B, V)\<close> succeeds, and its
  substitution is more general than \<open>\<tau>\<close> on \<open>Ftv(A) \<union> Ftv(B)\<close> (Theorem 5.20 of the base
  session, applied to the restriction of \<open>\<tau>\<close> to \<open>V\<close>).  With Theorem 3, the algorithm
  terminates successfully.\<close>

text \<open>The substitution of the output is more general than \<open>\<tau>\<close> even on the whole used set \<open>V\<close>
  (formalization only; the proof of Theorem 9 extends \<open>\<mu>\<close> in this way, with Proposition 3).\<close>

theorem Theorem_5_on_used:
  assumes A: "valid_ty A" and B: "valid_ty B" and V: "ftv A \<union> ftv B \<subseteq> fset V"
    and \<tau>: "ty_unifier \<tau> A B" and r: "unify A B V r"
  shows "\<exists>\<theta> V'. r = Some (\<theta>, V') \<and> more_general_on \<theta> \<tau> (fset V)"
proof -
  let ?\<tau> = "srestrict \<tau> (fset V)"
  have inv: "uinv ({|Upair A B|}, V)" using A B V by simp
  have v\<tau>: "valid_subst \<tau>" using \<tau> by (simp add: ty_unifier_def)
  have agree: "sagree ?\<tau> \<tau> (fset V)" by (rule sagree_srestrict)
  have aA: "sagree ?\<tau> \<tau> (ftv A)" by (rule sagree_mono[OF agree]) (use V in blast)
  have aB: "sagree ?\<tau> \<tau> (ftv B)" by (rule sagree_mono[OF agree]) (use V in blast)
  have "tsubst ?\<tau> A = tsubst \<tau> A" using aA by (rule tsubst_cong)
  moreover have "tsubst ?\<tau> B = tsubst \<tau> B" using aB by (rule tsubst_cong)
  moreover have "valid_subst ?\<tau>" using v\<tau> by (rule valid_srestrict)
  ultimately have u: "unifier ?\<tau> {|Upair A B|}"
    using \<tau> by (simp add: ty_unifier_def)
  have dom: "sdom ?\<tau> \<subseteq> fset V" by (simp add: sdom_srestrict)
  from r obtain \<E>' V' where steps: "({|Upair A B|}, V) \<Rrightarrow>\<^sub>u\<^sup>* (\<E>', V')"
    and nf: "normal (\<Rrightarrow>\<^sub>u) (\<E>', V')"
    and res: "if solved \<E>' then \<exists>\<theta>. represents \<theta> \<E>' \<and> r = Some (\<theta>, V') else r = None"
    unfolding unify_def by blast
  have sol: "solved \<E>'" using Theorem_5_20(2)[OF inv u dom steps nf] .
  with res obtain \<theta> where rep: "represents \<theta> \<E>'" and r_eq: "r = Some (\<theta>, V')" by auto
  have mg: "more_general_on (srestrict \<theta> (fset V)) ?\<tau> (fset V)"
    by (rule Theorem_5_20_more_general_on[OF inv u dom steps nf rep])
  then obtain \<mu> where v\<mu>: "valid_subst \<mu>"
    and eq: "\<forall>v \<in> fset V. vimg ?\<tau> v = tsubst \<mu> (vimg (srestrict \<theta> (fset V)) v)"
    unfolding more_general_on_iff by blast
  have "\<forall>v \<in> fset V. vimg \<tau> v = tsubst \<mu> (vimg \<theta> v)"
    using eq by (simp add: vimg_srestrict)
  then have "more_general_on \<theta> \<tau> (fset V)"
    unfolding more_general_on_iff using v\<mu> by blast
  with r_eq show ?thesis by blast
qed

theorem Theorem_5:
  assumes A: "valid_ty A" and B: "valid_ty B" and V: "ftv A \<union> ftv B \<subseteq> fset V"
    and \<tau>: "ty_unifier \<tau> A B" and r: "unify A B V r"
  shows "\<exists>\<theta> V'. r = Some (\<theta>, V') \<and> ty_more_general \<theta> \<tau> A B"
proof -
  obtain \<theta> V' where r_eq: "r = Some (\<theta>, V')" and mg: "more_general_on \<theta> \<tau> (fset V)"
    using Theorem_5_on_used[OF assms] by blast
  have "ty_more_general \<theta> \<tau> A B"
    using mg V unfolding ty_more_general_def more_general_on_iff by blast
  with r_eq show ?thesis by blast
qed

corollary Theorem_5_terminates:
  assumes "valid_ty A" and "valid_ty B" and "ftv A \<union> ftv B \<subseteq> fset V" and "ty_unifier \<tau> A B"
  shows "\<exists>\<theta> V'. unify A B V (Some (\<theta>, V'))"
proof -
  obtain r where r: "unify A B V r" using Theorem_3(2)[OF assms(1-3)] by blast
  with Theorem_5[OF assms r] obtain \<theta> V' where "r = Some (\<theta>, V')" by blast
  with r show ?thesis by blast
qed

text \<open>The output is a most general unifier (Definition 23).\<close>

corollary unify_mgu:
  assumes "valid_ty A" and "valid_ty B" and "ftv A \<union> ftv B \<subseteq> fset V"
    and "unify A B V (Some (\<theta>, V'))"
  shows "ty_mgu \<theta> A B"
proof -
  have "ty_unifier \<theta> A B" using assms(4) by (rule Theorem_4(2))
  moreover have "ty_more_general \<theta> \<tau> A B" if "ty_unifier \<tau> A B" for \<tau>
    using Theorem_5[OF assms(1-3) that assms(4)] by simp
  ultimately show ?thesis by (simp add: ty_mgu_def)
qed

subsection \<open>Proposition 3: the variables of the output\<close>

text \<open>The variables of a transformation step come from the equations, or they are new used
  variables: only rule EtypeEtype2 adds one, a fresh environment type variable.\<close>

lemma utr_vars:
  assumes "S \<Rrightarrow>\<^sub>u S'"
  shows "eqs_vars (fst S') \<subseteq> eqs_vars (fst S) \<union> (fset (snd S') - fset (snd S))"
  using assms
proof cases
  case (TvarTvar e \<alpha> \<E> V)
  then show ?thesis by auto
next
  case (TvarType e \<alpha> A \<E> V)
  have "eqs_vars (eqs_subst (tsingle \<alpha> A) \<E>) \<subseteq> eqs_vars \<E> \<union> ftv A"
    by (intro eqs_vars_eqs_subst_subset) (auto simp: vimg_tsingle)
  then show ?thesis using TvarType by auto
next
  case (FunFun e A B C D \<E> V)
  then show ?thesis by auto
next
  case (EvarEvar e \<rho> \<E> V)
  then show ?thesis by auto
next
  case (EvarEtype e \<rho> E \<E> V)
  have "eqs_vars (eqs_subst (esingle \<rho> E) \<E>) \<subseteq> eqs_vars \<E> \<union> ftv_env E"
    by (intro eqs_vars_eqs_subst_subset) (auto simp: vimg_esingle)
  then show ?thesis using EvarEtype by auto
next
  case (EtypeEtype1 e m \<rho> m' \<E> V)
  have "eqs_vars (pair_eqs m m') \<subseteq> ftv_env (Env m \<rho>) \<union> ftv_env (Env m' \<rho>)"
    by (rule eqs_vars_pair_eqs)
  then show ?thesis using EtypeEtype1 by (auto simp del: ftv_env.simps)
next
  case (EtypeEtype2 e m \<rho> m' \<rho>' \<E> \<rho>'' V)
  let ?\<theta> = "etype2_subst m \<rho> m' \<rho>' \<rho>''"
  let ?X = "insert (Inr \<rho>'') (ftv_env (Env m \<rho>) \<union> ftv_env (Env m' \<rho>'))"
  have img: "ftv (vimg ?\<theta> w) \<subseteq> insert w ?X" for w
    using ftv_vimg_etype2_subst[OF \<open>\<rho> \<noteq> \<rho>'\<close>, of m m' \<rho>'' w] .
  have \<rho>\<rho>': "Inr \<rho> \<in> ftv_env (Env m \<rho>)" "Inr \<rho>' \<in> ftv_env (Env m' \<rho>')"
    by (simp_all add: ftv_env_iff)
  have "eqs_vars (eqs_subst ?\<theta> \<E>) \<subseteq> eqs_vars \<E> \<union> ?X"
    using img by (intro eqs_vars_eqs_subst_subset) blast
  moreover have "eqs_vars (eqs_subst ?\<theta> (pair_eqs m m')) \<subseteq> ?X"
    using img eqs_vars_pair_eqs[of m m' \<rho> \<rho>'] \<rho>\<rho>'
    by (intro eqs_vars_eqs_subst_subset) blast
  moreover have "ftv (vimg ?\<theta> (Inr \<rho>)) \<subseteq> ?X" and "ftv (vimg ?\<theta> (Inr \<rho>')) \<subseteq> ?X"
    using img[of "Inr \<rho>"] img[of "Inr \<rho>'"] \<rho>\<rho>' by auto
  moreover have "eq_vars e = ftv_env (Env m \<rho>) \<union> ftv_env (Env m' \<rho>')"
    using EtypeEtype2 by (simp del: ftv_env.simps)
  moreover have "Inr \<rho>'' \<in> fset (snd S') - fset (snd S)"
    using EtypeEtype2 by simp
  ultimately show ?thesis
    using EtypeEtype2 \<rho>\<rho>' by (auto simp: etype2_eqs_vimg simp del: ftv_env.simps)
qed

lemma utr_V_mono:
  assumes "S \<Rrightarrow>\<^sub>u S'"
  shows "fset (snd S) \<subseteq> fset (snd S')"
  using assms by cases auto

lemma utr_steps_V_mono:
  assumes "S \<Rrightarrow>\<^sub>u\<^sup>* S'"
  shows "fset (snd S) \<subseteq> fset (snd S')"
  using assms by (induction rule: rtranclp_induct) (auto dest: utr_V_mono)

lemma utr_steps_vars:
  assumes "S \<Rrightarrow>\<^sub>u\<^sup>* S'"
  shows "eqs_vars (fst S') \<subseteq> eqs_vars (fst S) \<union> (fset (snd S') - fset (snd S))"
  using assms
proof (induction rule: rtranclp_induct)
  case base
  then show ?case by simp
next
  case (step S1 S2)
  have V1: "fset (snd S) \<subseteq> fset (snd S1)" using step.hyps(1) by (rule utr_steps_V_mono)
  have "eqs_vars (fst S2) \<subseteq> eqs_vars (fst S1) \<union> (fset (snd S2) - fset (snd S1))"
    using step.hyps(2) by (rule utr_vars)
  moreover have "fset (snd S1) \<subseteq> fset (snd S2)" using step.hyps(2) by (rule utr_V_mono)
  ultimately show ?case using step.IH V1 by auto
qed

lemma represents_svar:
  assumes "represents \<sigma> \<E>"
  shows "svar \<sigma> \<subseteq> eqs_vars \<E>"
proof
  fix w
  assume "w \<in> svar \<sigma>"
  then obtain v where v: "v \<in> sdom \<sigma>" and w: "w = v \<or> w \<in> ftv (vimg \<sigma> v)"
    by (auto simp: svar_def)
  from assms v obtain T where s: "solved_in \<E> v T" and T: "vimg \<sigma> v = T"
    by (rule represents_sdom)
  have e: "Upair (var_ty v) T |\<in>| \<E>" using s by (simp add: solved_in_def)
  have "v \<in> eq_vars (Upair (var_ty v) T)" by (cases v) simp_all
  moreover have "ftv T \<subseteq> eq_vars (Upair (var_ty v) T)" by auto
  ultimately show "w \<in> eqs_vars \<E>" using w T e eqs_varsI by blast
qed

text \<open>Proposition 3 in the dual convention: \<open>\<V>' \<subseteq> \<V>\<close> is \<open>V \<subseteq> V'\<close>, \<open>var(\<theta>) \<inter> \<V>' = \<emptyset>\<close> is
  \<open>var(\<theta>) \<subseteq> V'\<close>, and \<open>var(\<theta>) \<subseteq> Ftv(A) \<union> Ftv(B) \<union> \<V>\<close> is that a variable of \<open>\<theta>\<close> is a
  variable of \<open>A\<close> or \<open>B\<close>, or one of the new used variables \<open>V' - V\<close>, which are not in \<open>V\<close>.\<close>

theorem Proposition_3:
  assumes "valid_ty A" and "valid_ty B" and "ftv A \<union> ftv B \<subseteq> fset V"
    and "unify A B V (Some (\<theta>, V'))"
  shows "svar \<theta> \<subseteq> ftv A \<union> ftv B \<union> (fset V' - fset V)" and "fset V \<subseteq> fset V'"
    and "svar \<theta> \<subseteq> fset V'"
proof -
  from assms(4) obtain \<E>' where steps: "({|Upair A B|}, V) \<Rrightarrow>\<^sub>u\<^sup>* (\<E>', V')"
    and r: "represents \<theta> \<E>'"
    by (rule unify_SomeE)
  have inv: "uinv ({|Upair A B|}, V)" using assms(1-3) by simp
  have vars: "eqs_vars \<E>' \<subseteq> ftv A \<union> ftv B \<union> (fset V' - fset V)"
    using utr_steps_vars[OF steps] by simp
  have inv': "uinv (\<E>', V')" and VV': "fset V \<subseteq> fset V'"
    using utr_steps_uinv[OF steps inv] by simp_all
  have \<theta>\<E>: "svar \<theta> \<subseteq> eqs_vars \<E>'" using r by (rule represents_svar)
  show "svar \<theta> \<subseteq> ftv A \<union> ftv B \<union> (fset V' - fset V)" using \<theta>\<E> vars by blast
  show "fset V \<subseteq> fset V'" by (rule VV')
  show "svar \<theta> \<subseteq> fset V'" using \<theta>\<E> inv' by auto
qed

subsection \<open>The examples of Section 5.1\<close>

text \<open>Example (i) (note G30): with \<open>z \<notin> PVar(\<rho>\<^sub>1)\<close>, \<open>y \<notin> PVar(\<rho>\<^sub>2)\<close>, a fresh \<open>\<rho>\<^sub>3\<close> with
  \<open>PVar(\<rho>\<^sub>3) = PVar(\<rho>\<^sub>1) \<union> PVar(\<rho>\<^sub>2)\<close>, the implicit assumptions that the two types are
  well formed (\<open>x, y \<in> PVar(\<rho>\<^sub>1)\<close>, \<open>x, z \<in> PVar(\<rho>\<^sub>2)\<close>; so \<open>x\<close>, \<open>y\<close>, \<open>z\<close> are different), that
  \<open>\<alpha>\<^sub>1\<close> is different from \<open>\<alpha>\<^sub>2, \<beta>, \<gamma>\<close>, and that the variables of the two types are used and
  \<open>\<rho>\<^sub>3\<close> is not, one run of rule EtypeEtype2 gives a solved set, and unify returns
  \<open>[\<alpha>\<^sub>1 := \<alpha>\<^sub>2 \<rightarrow> \<alpha>\<^sub>2, \<rho>\<^sub>1 := {z : \<gamma>}\<rho>\<^sub>3, \<rho>\<^sub>2 := {y : \<beta>}\<rho>\<^sub>3]\<close> with \<open>\<rho>\<^sub>3\<close> added to the used set.
  Every run succeeds (Theorem 5), with a most general unifier.\<close>

context
  fixes x y z :: var and \<alpha>\<^sub>1 \<alpha>\<^sub>2 \<beta> \<gamma> :: tvar and \<rho>\<^sub>1 \<rho>\<^sub>2 \<rho>\<^sub>3 :: evar and V :: "(tvar + evar) fset"
  assumes pv1: "x |\<in>| pvar \<rho>\<^sub>1" "y |\<in>| pvar \<rho>\<^sub>1" "z |\<notin>| pvar \<rho>\<^sub>1"
    and pv2: "x |\<in>| pvar \<rho>\<^sub>2" "z |\<in>| pvar \<rho>\<^sub>2" "y |\<notin>| pvar \<rho>\<^sub>2"
    and pv3: "pvar \<rho>\<^sub>3 = pvar \<rho>\<^sub>1 |\<union>| pvar \<rho>\<^sub>2"
    and \<alpha>: "\<alpha>\<^sub>1 \<noteq> \<alpha>\<^sub>2" "\<alpha>\<^sub>1 \<noteq> \<beta>" "\<alpha>\<^sub>1 \<noteq> \<gamma>"
    and V: "{Inl \<alpha>\<^sub>1, Inl \<alpha>\<^sub>2, Inl \<beta>, Inl \<gamma>, Inr \<rho>\<^sub>1, Inr \<rho>\<^sub>2} \<subseteq> fset V" and \<rho>\<^sub>3: "Inr \<rho>\<^sub>3 |\<notin>| V"
begin

lemma example_5_1_i:
  defines "A \<equiv> TEnv (\<lbrace>x : TVar \<alpha>\<^sub>1\<rbrace> \<lbrace>y : TVar \<beta>\<rbrace> Env fmempty \<rho>\<^sub>1)"
    and "B \<equiv> TEnv (\<lbrace>x : TVar \<alpha>\<^sub>2 \<rightarrow> TVar \<alpha>\<^sub>2\<rbrace> \<lbrace>z : TVar \<gamma>\<rbrace> Env fmempty \<rho>\<^sub>2)"
    and "\<theta> \<equiv> (TVar(\<alpha>\<^sub>1 := TVar \<alpha>\<^sub>2 \<rightarrow> TVar \<alpha>\<^sub>2),
      (\<lambda>\<sigma>. Env fmempty \<sigma>)(\<rho>\<^sub>1 := \<lbrace>z : TVar \<gamma>\<rbrace> Env fmempty \<rho>\<^sub>3, \<rho>\<^sub>2 := \<lbrace>y : TVar \<beta>\<rbrace> Env fmempty \<rho>\<^sub>3))"
  shows "unify A B V (Some (\<theta>, finsert (Inr \<rho>\<^sub>3) V))"
    and "\<And>r. unify A B V r \<Longrightarrow> \<exists>\<theta>' V'. r = Some (\<theta>', V') \<and> ty_mgu \<theta>' A B"
proof -
  have xyz: "x \<noteq> y" "x \<noteq> z" "y \<noteq> z" using pv1 pv2 by auto
  have \<rho>12: "\<rho>\<^sub>1 \<noteq> \<rho>\<^sub>2" using pv1(2) pv2(3) by auto
  have \<rho>13: "\<rho>\<^sub>3 \<noteq> \<rho>\<^sub>1" and \<rho>23: "\<rho>\<^sub>3 \<noteq> \<rho>\<^sub>2" using V \<rho>\<^sub>3 by auto
  let ?m = "fmupd x (TVar \<alpha>\<^sub>1) (fmupd y (TVar \<beta>) fmempty)"
  let ?m' = "fmupd x (TVar \<alpha>\<^sub>2 \<rightarrow> TVar \<alpha>\<^sub>2) (fmupd z (TVar \<gamma>) fmempty)"
  have A: "A = TEnv (Env ?m \<rho>\<^sub>1)" and B: "B = TEnv (Env ?m' \<rho>\<^sub>2)" by (simp_all add: A_def B_def)
  have vA: "valid_ty A" and vB: "valid_ty B"
    using pv1 pv2 xyz by (simp_all add: A B)
  have VAB: "ftv A \<union> ftv B \<subseteq> fset V"
    using V by (auto simp: A B ftv_env_iff simp del: ftv_env.simps split: if_splits)
  let ?e = "Upair A B"
  have bd: "bdiff ?m ?m' = fmupd y (TVar \<beta>) fmempty" "bdiff ?m' ?m = fmupd z (TVar \<gamma>) fmempty"
    using xyz by (simp_all add: bdiff_def)
  have pe: "pair_eqs ?m ?m' = {|Upair (TVar \<alpha>\<^sub>1) (TVar \<alpha>\<^sub>2 \<rightarrow> TVar \<alpha>\<^sub>2)|}"
  proof (rule fset_eqI)
    fix e
    show "e |\<in>| pair_eqs ?m ?m' \<longleftrightarrow> e |\<in>| {|Upair (TVar \<alpha>\<^sub>1) (TVar \<alpha>\<^sub>2 \<rightarrow> TVar \<alpha>\<^sub>2)|}"
      using xyz by (auto simp: fmember_pair_eqs split: if_splits)
  qed
  let ?\<theta>2 = "etype2_subst ?m \<rho>\<^sub>1 ?m' \<rho>\<^sub>2 \<rho>\<^sub>3"
  let ?e1 = "Upair (TVar \<alpha>\<^sub>1) (TVar \<alpha>\<^sub>2 \<rightarrow> TVar \<alpha>\<^sub>2)"
  let ?e2 = "Upair (TEnv (Env fmempty \<rho>\<^sub>1)) (TEnv (\<lbrace>z : TVar \<gamma>\<rbrace> Env fmempty \<rho>\<^sub>3))"
  let ?e3 = "Upair (TEnv (Env fmempty \<rho>\<^sub>2)) (TEnv (\<lbrace>y : TVar \<beta>\<rbrace> Env fmempty \<rho>\<^sub>3))"
  let ?E2 = "{|?e1, ?e2, ?e3|}"
  have eqs: "etype2_eqs ?m \<rho>\<^sub>1 ?m' \<rho>\<^sub>2 \<rho>\<^sub>3 = ?E2"
    unfolding etype2_eqs_def bd pe by (simp add: etype2_subst_apply fmmap_fmupd finsert_commute)
  have ns: "\<not> eq_solved {|?e|} ?e"
  proof
    assume "eq_solved {|?e|} ?e"
    then obtain v T where "?e = Upair (var_ty v) T" by (auto simp: eq_solved_def)
    then have "var_ty v = TEnv (Env ?m \<rho>\<^sub>1) \<or> var_ty v = TEnv (Env ?m' \<rho>\<^sub>2)" by (auto simp: A B)
    then show False by (cases v) auto
  qed
  have cond: "etype2_cond ?m \<rho>\<^sub>1 ?m' \<rho>\<^sub>2"
    using pv1 pv2 by (auto simp: etype2_cond_def bd)
  have "(finsert ?e {||}, V) \<Rrightarrow>\<^sub>u
      (eqs_subst ?\<theta>2 {||} |\<union>| etype2_eqs ?m \<rho>\<^sub>1 ?m' \<rho>\<^sub>2 \<rho>\<^sub>3, finsert (Inr \<rho>\<^sub>3) V)"
    using ns \<rho>12 \<rho>\<^sub>3 pv3 cond by (intro utr.EtypeEtype2) (simp_all add: A B)
  then have step: "({|?e|}, V) \<Rrightarrow>\<^sub>u (?E2, finsert (Inr \<rho>\<^sub>3) V)" by (simp add: eqs)
  have ne: "?e1 \<noteq> ?e2" "?e1 \<noteq> ?e3" "?e2 \<noteq> ?e3" using \<rho>12 by auto
  have s1: "solved_in ?E2 (Inl \<alpha>\<^sub>1) (TVar \<alpha>\<^sub>2 \<rightarrow> TVar \<alpha>\<^sub>2)"
    using \<alpha> ne by (simp add: solved_in_def finsert_fminus_if fmmap_fmupd)
  have s2: "solved_in ?E2 (Inr \<rho>\<^sub>1) (TEnv (\<lbrace>z : TVar \<gamma>\<rbrace> Env fmempty \<rho>\<^sub>3))"
    using \<rho>12 \<rho>13 pv1 pv2 pv3 ne
    by (simp add: solved_in_def valid_vsubst_Inr valid_esingle_iff finsert_fminus_if fmmap_fmupd)
  have s3: "solved_in ?E2 (Inr \<rho>\<^sub>2) (TEnv (\<lbrace>y : TVar \<beta>\<rbrace> Env fmempty \<rho>\<^sub>3))"
    using \<rho>12 \<rho>23 pv1 pv2 pv3 ne
    by (simp add: solved_in_def valid_vsubst_Inr valid_esingle_iff finsert_fminus_if fmmap_fmupd)
  have sol: "solved ?E2"
    unfolding solved_def eq_solved_def
  proof (intro allI impI)
    fix e
    assume "e |\<in>| ?E2"
    then have "e = Upair (var_ty (Inl \<alpha>\<^sub>1)) (TVar \<alpha>\<^sub>2 \<rightarrow> TVar \<alpha>\<^sub>2) \<or>
        e = Upair (var_ty (Inr \<rho>\<^sub>1)) (TEnv (\<lbrace>z : TVar \<gamma>\<rbrace> Env fmempty \<rho>\<^sub>3)) \<or>
        e = Upair (var_ty (Inr \<rho>\<^sub>2)) (TEnv (\<lbrace>y : TVar \<beta>\<rbrace> Env fmempty \<rho>\<^sub>3))"
      by simp
    then show "\<exists>v T. e = Upair (var_ty v) T \<and> solved_in ?E2 v T"
      using s1 s2 s3 by blast
  qed
  define ch where "ch e = (if e = ?e1 then (Inl \<alpha>\<^sub>1, TVar \<alpha>\<^sub>2 \<rightarrow> TVar \<alpha>\<^sub>2)
      else if e = ?e2 then (Inr \<rho>\<^sub>1, TEnv (\<lbrace>z : TVar \<gamma>\<rbrace> Env fmempty \<rho>\<^sub>3))
      else (Inr \<rho>\<^sub>2, TEnv (\<lbrace>y : TVar \<beta>\<rbrace> Env fmempty \<rho>\<^sub>3)))" for e
  have ch: "ch ?e1 = (Inl \<alpha>\<^sub>1, TVar \<alpha>\<^sub>2 \<rightarrow> TVar \<alpha>\<^sub>2)"
    "ch ?e2 = (Inr \<rho>\<^sub>1, TEnv (\<lbrace>z : TVar \<gamma>\<rbrace> Env fmempty \<rho>\<^sub>3))"
    "ch ?e3 = (Inr \<rho>\<^sub>2, TEnv (\<lbrace>y : TVar \<beta>\<rbrace> Env fmempty \<rho>\<^sub>3))"
    using ne by (simp_all only: ch_def if_True if_False) simp_all
  have rep: "represents \<theta> ?E2"
    unfolding represents_def
  proof (rule exI[of _ ch], intro conjI allI impI)
    fix e
    assume "e |\<in>| ?E2"
    then have e: "e = ?e1 \<or> e = ?e2 \<or> e = ?e3" by simp
    then show "e = Upair (var_ty (fst (ch e))) (snd (ch e))" using ch by auto
    from e show "solved_in ?E2 (fst (ch e)) (snd (ch e))" using ch s1 s2 s3 by auto
    from e show "vimg \<theta> (fst (ch e)) = snd (ch e)" using ch \<rho>12 by (auto simp: \<theta>_def)
  next
    fix v
    assume nv: "\<forall>e. e |\<in>| ?E2 \<longrightarrow> fst (ch e) \<noteq> v"
    have "v \<noteq> Inl \<alpha>\<^sub>1" "v \<noteq> Inr \<rho>\<^sub>1" "v \<noteq> Inr \<rho>\<^sub>2"
      using nv[rule_format, of ?e1] nv[rule_format, of ?e2] nv[rule_format, of ?e3] ch by auto
    then show "vimg \<theta> v = var_ty v" by (cases v) (auto simp: \<theta>_def)
  qed
  have nf: "normal (\<Rrightarrow>\<^sub>u) (?E2, finsert (Inr \<rho>\<^sub>3) V)" using sol by (rule solved_normal)
  have steps: "({|?e|}, V) \<Rrightarrow>\<^sub>u\<^sup>* (?E2, finsert (Inr \<rho>\<^sub>3) V)"
    using step by (rule r_into_rtranclp)
  have res: "unify A B V (Some (\<theta>, finsert (Inr \<rho>\<^sub>3) V))"
    using steps nf sol rep by (rule unifyI_Some)
  show "unify A B V (Some (\<theta>, finsert (Inr \<rho>\<^sub>3) V))" by (rule res)
  show "\<exists>\<theta>' V'. r = Some (\<theta>', V') \<and> ty_mgu \<theta>' A B" if r: "unify A B V r" for r
  proof -
    have "ty_unifier \<theta> A B" using res by (rule Theorem_4(2))
    with vA vB VAB r obtain \<theta>' V' where r': "r = Some (\<theta>', V')"
      using Theorem_5 by blast
    with vA vB VAB r have "ty_mgu \<theta>' A B" by (intro unify_mgu) simp_all
    with r' show ?thesis by blast
  qed
qed

end

text \<open>Example (ii) (note G30): for \<open>x \<noteq> y\<close> with \<open>x, y \<in> PVar(\<rho>)\<close>, no type substitution makes
  \<open>{x : \<alpha>}\<rho>\<close> and \<open>{y : \<beta>}\<rho>\<close> equal (\<open>\<rho>\<theta>\<close> binds neither \<open>x\<close> nor \<open>y\<close>), so every run of unify
  fails, and there is a run.\<close>

lemma example_5_1_ii:
  assumes xy: "x \<noteq> y" and pv: "x |\<in>| pvar \<rho>" "y |\<in>| pvar \<rho>"
    and V: "ftv (TEnv (\<lbrace>x : TVar \<alpha>\<rbrace> Env fmempty \<rho>)) \<union> ftv (TEnv (\<lbrace>y : TVar \<beta>\<rbrace> Env fmempty \<rho>)) \<subseteq> fset V"
  shows "\<not> ty_unifier \<theta> (TEnv (\<lbrace>x : TVar \<alpha>\<rbrace> Env fmempty \<rho>)) (TEnv (\<lbrace>y : TVar \<beta>\<rbrace> Env fmempty \<rho>))"
    and "\<exists>r. unify (TEnv (\<lbrace>x : TVar \<alpha>\<rbrace> Env fmempty \<rho>)) (TEnv (\<lbrace>y : TVar \<beta>\<rbrace> Env fmempty \<rho>)) V r"
    and "unify (TEnv (\<lbrace>x : TVar \<alpha>\<rbrace> Env fmempty \<rho>)) (TEnv (\<lbrace>y : TVar \<beta>\<rbrace> Env fmempty \<rho>)) V r \<Longrightarrow> r = None"
proof -
  let ?A = "TEnv (\<lbrace>x : TVar \<alpha>\<rbrace> Env fmempty \<rho>)" and ?B = "TEnv (\<lbrace>y : TVar \<beta>\<rbrace> Env fmempty \<rho>)"
  have no: "\<not> ty_unifier \<tau> ?A ?B" for \<tau>
  proof
    assume "ty_unifier \<tau> ?A ?B"
    then have v: "valid_subst \<tau>" and eq: "tsubst \<tau> ?A = tsubst \<tau> ?B" by (simp_all add: ty_unifier_def)
    from eq have "edom (esubst \<tau> (\<lbrace>x : TVar \<alpha>\<rbrace> Env fmempty \<rho>)) = edom (esubst \<tau> (\<lbrace>y : TVar \<beta>\<rbrace> Env fmempty \<rho>))"
      by simp
    then have dom: "finsert x (edom (snd \<tau> \<rho>)) = finsert y (edom (snd \<tau> \<rho>))"
      by (simp add: edom_esubst)
    have "edom (snd \<tau> \<rho>) |\<inter>| pvar \<rho> = {||}" using v by (rule valid_substD)
    then have "x |\<notin>| edom (snd \<tau> \<rho>)" using pv(1) by auto
    moreover have "x |\<in>| finsert y (edom (snd \<tau> \<rho>))" using dom by (metis finsertI1)
    ultimately show False using xy by simp
  qed
  show "\<not> ty_unifier \<theta> ?A ?B" by (rule no)
  have vA: "valid_ty ?A" and vB: "valid_ty ?B" using pv by (simp_all add: valid_env_ext)
  show "\<exists>r. unify ?A ?B V r" using vA vB V by (rule Theorem_3(2))
  show "r = None" if "unify ?A ?B V r"
  proof (cases r)
    case (Some p)
    obtain \<theta>' V' where "p = (\<theta>', V')" by (cases p)
    with Some that have "unify ?A ?B V (Some (\<theta>', V'))" by simp
    then have "ty_unifier \<theta>' ?A ?B" by (rule Theorem_4(2))
    with no show ?thesis by blast
  qed simp
qed

end
