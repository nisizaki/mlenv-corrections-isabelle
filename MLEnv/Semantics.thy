theory Semantics
  imports Untyped Lambda_Calculus
begin

section \<open>The translation semantics of \<open>\<lambda>\<^sub>e\<^sub>n\<^sub>v\<close> (Section 2.3)\<close>

text \<open>
  Definition 3, Proposition 1, Definition 4 and Proposition 2 of \<^verbatim>\<open>md/2-3-revised.md\<close>
  (notes G5--G8).

  The paper assumes \<open>\<lambda>\<close>-terms equal and if and a one-to-one coding \<open>\<lceil>-\<rceil>\<close> of the variables
  into Church numerals, but does not define equal and if (note G7).  The formalization
  states the properties of note G7 as the assumptions of a locale, and proves the two
  propositions in the locale (decision 5 of \<^verbatim>\<open>PLAN.md\<close>).  At the end, the locale is
  interpreted with the Church numerals and the \<open>\<lambda>\<close>-terms of the theory \<open>Lambda_Calculus\<close>,
  so the assumptions can be met.

  The \<open>\<lambda>\<close>-terms have de Bruijn indices.  The fresh variable \<open>v\<close> of the clause for \<open>\<lambda>x.M\<close> in
  Definition 4 is the index 0 of the new abstraction, and the environment \<open>\<rho>\<close> is lifted
  under it; this is the condition of note G6 that \<open>v\<close> does not occur free in \<open>\<rho>\<close>.

  The locale is general in the coding and in if and equal, as the paper remarks that other
  numerals could be used if an equal is given for them.
\<close>

subsection \<open>lookup\<close>

text \<open>\<open>lookup = \<lambda>r x. r x\<close> (Definition 3).  It does not depend on the parameters of the locale
  below, so it is defined before it.\<close>

definition lookup :: dB where
  "lookup = LAbs (LAbs (LVar 1 \<degree> LVar 0))"

lemma dclosed_lookup [simp]: "dclosed lookup"
  by (simp add: lookup_def)

lemma lookup_app: "lookup \<degree> R \<degree> X \<leadsto>\<^sub>\<beta>\<^sup>* R \<degree> X"
proof -
  have "lookup \<degree> R \<degree> X \<leadsto>\<^sub>\<beta> LAbs (dlift R 0 \<degree> LVar 0) \<degree> X"
    unfolding lookup_def by (intro lbeta.appL lbeta_beta') (simp add: dsubst_LVar)
  also have "\<dots> \<leadsto>\<^sub>\<beta> R \<degree> X"
    by (rule lbeta_beta') (simp add: dsubst_LVar)
  finally show ?thesis .
qed

subsection \<open>The locale\<close>

locale env_semantics =
  fixes lif lequal ltrue lfalse :: dB
    and code :: "var \<Rightarrow> dB"
  assumes dclosed_lif: "dclosed lif"
    and dclosed_lequal: "dclosed lequal"
    and dclosed_code: "dclosed (code x)"
    and lif_true: "lif \<degree> ltrue \<degree> P \<degree> Q =\<^sub>\<beta> P"
    and lif_false: "lif \<degree> lfalse \<degree> P \<degree> Q =\<^sub>\<beta> Q"
    and lequal_same: "lequal \<degree> code x \<degree> code x =\<^sub>\<beta> ltrue"
    and lequal_diff: "x \<noteq> y \<Longrightarrow> lequal \<degree> code y \<degree> code x =\<^sub>\<beta> lfalse"
begin

text \<open>\<open>lif\<close>, \<open>lequal\<close> and \<open>code x\<close> are the if, the equal and \<open>\<lceil>x\<rceil>\<close> of the paper.  The
  equations are those of note G7.  The closedness of the three terms is an assumption of
  the formalization (proposed as note G49): with de Bruijn indices, \<open>lif\<close> and \<open>lequal\<close> stand
  under the four binders of \<open>extend\<close> without lifting, and \<open>sem_dsubst\<close> needs it.  With
  names, it says that the fresh variable \<open>v\<close> of Definition 4 does not occur in if and equal.
  The instance with Church numerals at the end of this theory satisfies it.\<close>

declare dclosed_lif [simp] dclosed_lequal [simp] dclosed_code [simp]

subsection \<open>Definition 3 and Proposition 1\<close>

text \<open>\<open>extend = \<lambda>r x q i. if (equal i x) q (r i)\<close>.  Under the four binders of \<open>extend\<close>, the
  indices of \<open>r\<close>, \<open>x\<close>, \<open>q\<close> and \<open>i\<close> are 3, 2, 1 and 0.  (\<open>lookup\<close> is defined above.)\<close>

definition extend :: dB where
  "extend = LAbs (LAbs (LAbs (LAbs (lif \<degree> (lequal \<degree> LVar 0 \<degree> LVar 2) \<degree> LVar 1 \<degree> (LVar 3 \<degree> LVar 0)))))"

lemmas Definition_3 = extend_def lookup_def

lemma dclosed_extend [simp]: "dclosed extend"
  by (simp add: extend_def)

lemma extend_app: "extend \<degree> R \<degree> X \<degree> Q \<degree> I \<leadsto>\<^sub>\<beta>\<^sup>* lif \<degree> (lequal \<degree> I \<degree> X) \<degree> Q \<degree> (R \<degree> I)"
proof -
  have "extend \<degree> R \<degree> X \<degree> Q \<degree> I \<leadsto>\<^sub>\<beta>
      LAbs (LAbs (LAbs (lif \<degree> (lequal \<degree> LVar 0 \<degree> LVar 2) \<degree> LVar 1 \<degree> (liftn 3 R 0 \<degree> LVar 0))))
      \<degree> X \<degree> Q \<degree> I"
    unfolding extend_def
    by (intro lbeta.appL lbeta_beta') (simp add: liftn_calc dsubst_LVar numeral_3_eq_3)
  also have "\<dots> \<leadsto>\<^sub>\<beta>
      LAbs (LAbs (lif \<degree> (lequal \<degree> LVar 0 \<degree> liftn 2 X 0) \<degree> LVar 1 \<degree> (liftn 2 R 0 \<degree> LVar 0)))
      \<degree> Q \<degree> I"
    by (intro lbeta.appL lbeta_beta')
      (simp add: liftn_calc dsubst_LVar numeral_3_eq_3 numeral_2_eq_2)
  also have "\<dots> \<leadsto>\<^sub>\<beta>
      LAbs (lif \<degree> (lequal \<degree> LVar 0 \<degree> liftn 1 X 0) \<degree> liftn 1 Q 0 \<degree> (liftn 1 R 0 \<degree> LVar 0)) \<degree> I"
    by (intro lbeta.appL lbeta_beta') (simp add: liftn_calc dsubst_LVar numeral_2_eq_2)
  also have "\<dots> \<leadsto>\<^sub>\<beta> lif \<degree> (lequal \<degree> I \<degree> X) \<degree> Q \<degree> (R \<degree> I)"
    by (rule lbeta_beta') (simp add: liftn_calc dsubst_LVar)
  finally show ?thesis .
qed

proposition lookup_extend_same:
  "lookup \<degree> (extend \<degree> M \<degree> code x \<degree> N) \<degree> code x =\<^sub>\<beta> N"
proof -
  have "lookup \<degree> (extend \<degree> M \<degree> code x \<degree> N) \<degree> code x \<leadsto>\<^sub>\<beta>\<^sup>* extend \<degree> M \<degree> code x \<degree> N \<degree> code x"
    by (rule lookup_app)
  also have "\<dots> \<leadsto>\<^sub>\<beta>\<^sup>* lif \<degree> (lequal \<degree> code x \<degree> code x) \<degree> N \<degree> (M \<degree> code x)"
    by (rule extend_app)
  finally have "lookup \<degree> (extend \<degree> M \<degree> code x \<degree> N) \<degree> code x =\<^sub>\<beta>
      lif \<degree> (lequal \<degree> code x \<degree> code x) \<degree> N \<degree> (M \<degree> code x)"
    by (rule lbeta_reds_eq)
  also have "\<dots> =\<^sub>\<beta> lif \<degree> ltrue \<degree> N \<degree> (M \<degree> code x)"
    by (intro lbeta_eq_LApp equivclp_refl lequal_same)
  also have "\<dots> =\<^sub>\<beta> N"
    by (rule lif_true)
  finally show ?thesis .
qed

proposition lookup_extend_other:
  assumes "x \<noteq> y"
  shows "lookup \<degree> (extend \<degree> M \<degree> code x \<degree> N) \<degree> code y =\<^sub>\<beta> lookup \<degree> M \<degree> code y"
proof -
  have "lookup \<degree> (extend \<degree> M \<degree> code x \<degree> N) \<degree> code y \<leadsto>\<^sub>\<beta>\<^sup>* extend \<degree> M \<degree> code x \<degree> N \<degree> code y"
    by (rule lookup_app)
  also have "\<dots> \<leadsto>\<^sub>\<beta>\<^sup>* lif \<degree> (lequal \<degree> code y \<degree> code x) \<degree> N \<degree> (M \<degree> code y)"
    by (rule extend_app)
  finally have "lookup \<degree> (extend \<degree> M \<degree> code x \<degree> N) \<degree> code y =\<^sub>\<beta>
      lif \<degree> (lequal \<degree> code y \<degree> code x) \<degree> N \<degree> (M \<degree> code y)"
    by (rule lbeta_reds_eq)
  also have "\<dots> =\<^sub>\<beta> lif \<degree> lfalse \<degree> N \<degree> (M \<degree> code y)"
    using assms by (intro lbeta_eq_LApp equivclp_refl lequal_diff)
  also have "\<dots> =\<^sub>\<beta> M \<degree> code y"
    by (rule lif_false)
  also have "\<dots> =\<^sub>\<beta> lookup \<degree> M \<degree> code y"
    by (rule equivclp_sym, rule lbeta_reds_eq, rule lookup_app)
  finally show ?thesis .
qed

lemmas Proposition_1 = lookup_extend_same lookup_extend_other

text \<open>The coding is one-to-one unless \<open>=\<^sub>\<beta>\<close> identifies all terms: if two different variables
  had the same code, true and false would be equal, and then any two terms would be.  (The
  paper assumes a one-to-one coding; the equations of note G7 imply it in this sense.  For
  the Church numerals, \<open>inj_church\<close> shows it directly.)\<close>

lemma code_inj_or_trivial:
  assumes "x \<noteq> y" and "code x = code y"
  shows "P =\<^sub>\<beta> Q"
proof -
  have "ltrue =\<^sub>\<beta> lfalse"
  proof -
    have "lequal \<degree> code y \<degree> code x =\<^sub>\<beta> ltrue"
      using lequal_same[of y] assms(2) by simp
    moreover have "lequal \<degree> code y \<degree> code x =\<^sub>\<beta> lfalse"
      using lequal_diff[OF assms(1)] .
    ultimately show ?thesis
      by (blast intro: equivclp_trans equivclp_sym)
  qed
  have "P =\<^sub>\<beta> lif \<degree> ltrue \<degree> P \<degree> Q"
    by (rule equivclp_sym, rule lif_true)
  also have "\<dots> =\<^sub>\<beta> lif \<degree> lfalse \<degree> P \<degree> Q"
    using \<open>ltrue =\<^sub>\<beta> lfalse\<close> by (intro lbeta_eq_LApp equivclp_refl)
  also have "\<dots> =\<^sub>\<beta> Q"
    by (rule lif_false)
  finally show ?thesis .
qed

subsection \<open>Definition 4: the translation\<close>

text \<open>\<open>sem M \<rho>\<close> is \<open>\<lbrakk>M\<rbrakk>(\<rho>)\<close>.\<close>

fun sem :: "trm \<Rightarrow> dB \<Rightarrow> dB" where
    "sem (Var x) \<rho> = lookup \<degree> \<rho> \<degree> code x"
  | "sem (Lam x M) \<rho> = LAbs (sem M (extend \<degree> dlift \<rho> 0 \<degree> code x \<degree> LVar 0))"
  | "sem (App M N) \<rho> = sem M \<rho> \<degree> sem N \<rho>"
  | "sem Id \<rho> = \<rho>"
  | "sem (Extn M x N) \<rho> = extend \<degree> sem N \<rho> \<degree> code x \<degree> sem M \<rho>"
  | "sem (Comp M N) \<rho> = sem M (sem N \<rho>)"

lemmas Definition_4 = sem.simps

text \<open>The substitution property of note G8: substitution into the translation is
  substitution into the environment.\<close>

lemma sem_dsubst: "(sem M \<rho>)\<llangle>s/k\<rrangle> = sem M (\<rho>\<llangle>s/k\<rrangle>)"
proof (induct M arbitrary: \<rho> s k)
  case (Lam x M)
  have "dlift (\<rho>\<llangle>s/k\<rrangle>) 0 = (dlift \<rho> 0)\<llangle>dlift s 0/k + 1\<rrangle>"
    by (rule dlift_dsubst_lt) simp
  with Lam show ?case by simp
qed simp_all

text \<open>The property of note G8 for the case CompR: \<open>\<beta>\<close>-equal environments give
  \<open>\<beta>\<close>-equal translations.\<close>

lemma sem_cong: "\<rho> =\<^sub>\<beta> \<rho>' \<Longrightarrow> sem M \<rho> =\<^sub>\<beta> sem M \<rho>'"
proof (induct M arbitrary: \<rho> \<rho>')
  case (Var x)
  then show ?case by (simp add: lbeta_eq_LApp)
next
  case (Lam x M)
  then have "extend \<degree> dlift \<rho> 0 \<degree> code x \<degree> LVar 0 =\<^sub>\<beta> extend \<degree> dlift \<rho>' 0 \<degree> code x \<degree> LVar 0"
    by (simp add: lbeta_eq_LApp lbeta_eq_dlift)
  with Lam show ?case by (simp add: lbeta_eq_LAbs)
next
  case (App M N)
  then show ?case by (simp add: lbeta_eq_LApp)
next
  case Id
  then show ?case by simp
next
  case (Extn M x N)
  then show ?case by (simp add: lbeta_eq_LApp)
next
  case (Comp M N)
  then show ?case by simp
qed

subsection \<open>Proposition 2: soundness of the reduction\<close>

proposition sem_red: "M \<rightarrow>\<^sub>e\<^sub>n\<^sub>v N \<Longrightarrow> sem M \<rho> =\<^sub>\<beta> sem N \<rho>"
proof (induct arbitrary: \<rho> rule: red.induct)
  case (VarRef x M N)
  show ?case by (simp add: lookup_extend_same)
next
  case (VarSkip x y M N)
  then show ?case by (simp add: lookup_extend_other)
next
  case (Beta1 x M L N)
  have "sem (App (Comp (Lam x M) L) N) \<rho> \<leadsto>\<^sub>\<beta> sem (Comp M (Extn N x L)) \<rho>"
    by (simp add: lbeta_beta' sem_dsubst)
  then show ?case by (rule r_into_equivclp)
next
  case (Beta2 x M N)
  have "sem (App (Lam x M) N) \<rho> \<leadsto>\<^sub>\<beta> sem (Comp M (Extn N x Id)) \<rho>"
    by (simp add: lbeta_beta' sem_dsubst)
  then show ?case by (rule r_into_equivclp)
next
  case (AppL M M' N)
  then show ?case by (simp add: lbeta_eq_LAppL)
next
  case (AppR N N' M)
  then show ?case by (simp add: lbeta_eq_LAppR)
next
  case (Lam M M' x)
  then show ?case by (simp add: lbeta_eq_LAbs)
next
  case (CompL M M' N)
  then show ?case by simp
next
  case (CompR N N' M)
  then show ?case by (simp add: sem_cong)
next
  case (ExtnL M M' x N)
  then show ?case by (simp add: lbeta_eq_LAppR)
next
  case (ExtnR N N' M x)
  then show ?case by (simp add: lbeta_eq_LAppL lbeta_eq_LAppR)
qed simp_all

lemmas Proposition_2 = sem_red

text \<open>The cases of the proof of Proposition 2 that are syntactic identities (notes G5 and
  G8), stated as equations.\<close>

lemma sem_DExtn_eq: "sem (Comp (Extn M x N) L) \<rho> = sem (Extn (Comp M L) x (Comp N L)) \<rho>"
  and sem_Assoc_eq: "sem (Comp (Comp L M) N) \<rho> = sem (Comp L (Comp M N)) \<rho>"
  and sem_IdL_eq: "sem (Comp Id M) \<rho> = sem M \<rho>"
  and sem_IdR_eq: "sem (Comp M Id) \<rho> = sem M \<rho>"
  and sem_DApp_eq: "sem (Comp (App M N) L) \<rho> = sem (App (Comp M L) (Comp N L)) \<rho>"
  by simp_all

text \<open>Proposition 2 for reduction sequences.\<close>

corollary sem_red_steps: "M \<rightarrow>\<^sub>e\<^sub>n\<^sub>v\<^sup>* N \<Longrightarrow> sem M \<rho> =\<^sub>\<beta> sem N \<rho>"
  by (induct rule: rtranclp_induct) (auto intro: equivclp_trans sem_red)

text \<open>The term of note G6: for \<open>x \<noteq> y\<close>, \<open>\<lbrakk>\<lambda>x.\<lambda>y.x\<rbrakk>(\<rho>)\<close> is \<open>\<beta>\<close>-equal to \<open>\<lambda>v\<^sub>1.\<lambda>v\<^sub>2.v\<^sub>1\<close>
  (the index 1 under two abstractions).  So no variable is captured, and the translation
  agrees with \<open>((\<lambda>x.\<lambda>y.x)M)N \<rightarrow>\<^sup>* M\<close>.\<close>

lemma sem_example_G6:
  assumes "x \<noteq> y"
  shows "sem (Lam x (Lam y (Var x))) \<rho> =\<^sub>\<beta> LAbs (LAbs (LVar 1))"
proof -
  let ?\<rho>1 = "extend \<degree> dlift \<rho> 0 \<degree> code x \<degree> LVar 0"
  have eq1: "lookup \<degree> (extend \<degree> dlift ?\<rho>1 0 \<degree> code y \<degree> LVar 0) \<degree> code x =\<^sub>\<beta>
      lookup \<degree> dlift ?\<rho>1 0 \<degree> code x"
    using assms by (intro lookup_extend_other) simp
  have "dlift ?\<rho>1 0 = extend \<degree> dlift (dlift \<rho> 0) 0 \<degree> code x \<degree> LVar 1"
    by simp
  then have eq2: "lookup \<degree> dlift ?\<rho>1 0 \<degree> code x =\<^sub>\<beta> LVar 1"
    using lookup_extend_same[of "dlift (dlift \<rho> 0) 0" x "LVar 1"] by simp
  from eq1 eq2 have "lookup \<degree> (extend \<degree> dlift ?\<rho>1 0 \<degree> code y \<degree> LVar 0) \<degree> code x =\<^sub>\<beta> LVar 1"
    by (rule equivclp_trans)
  then show ?thesis by (simp add: lbeta_eq_LAbs)
qed

end

subsection \<open>The assumptions can be met\<close>

text \<open>With the Church numerals as the coding of the variables (which are natural numbers),
  and the \<open>\<lambda>\<close>-terms of the theory \<open>Lambda_Calculus\<close> as true, false, if and equal, the
  assumptions of the locale hold.  So Propositions 1 and 2 hold for this instance: for
  example, \<open>church.Proposition_2\<close>.\<close>

interpretation church: env_semantics cif cequal ctrue cfalse church
proof
  show "cequal \<degree> church x \<degree> church x =\<^sub>\<beta> ctrue" for x
    using cequal_church[of x x] by simp
  show "cequal \<degree> church y \<degree> church x =\<^sub>\<beta> cfalse" if "x \<noteq> y" for x y
    using cequal_church[of y x] that by simp
qed (simp_all add: cif_ctrue cif_cfalse)

end
