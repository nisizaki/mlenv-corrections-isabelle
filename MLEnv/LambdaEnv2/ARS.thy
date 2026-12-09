theory ARS
  imports Main
begin

section \<open>Abstract rewriting\<close>

text \<open>
  A small self-contained theory of abstract rewriting (decision 4 of \<^verbatim>\<open>PLAN.md\<close>).
  Relations are binary predicates; \<open>R\<^sup>*\<^sup>*\<close> is the reflexive transitive closure.
  It provides confluence, local confluence, termination, normal forms, Newman's lemma,
  confluence from the diamond property, and Lemma 3.1 (the interpretation method).
\<close>

definition joinable :: "('a \<Rightarrow> 'a \<Rightarrow> bool) \<Rightarrow> 'a \<Rightarrow> 'a \<Rightarrow> bool" where
  "joinable R a b \<longleftrightarrow> (\<exists>c. R\<^sup>*\<^sup>* a c \<and> R\<^sup>*\<^sup>* b c)"

definition CR :: "('a \<Rightarrow> 'a \<Rightarrow> bool) \<Rightarrow> bool" where
  "CR R \<longleftrightarrow> (\<forall>a b c. R\<^sup>*\<^sup>* a b \<longrightarrow> R\<^sup>*\<^sup>* a c \<longrightarrow> joinable R b c)"

definition WCR :: "('a \<Rightarrow> 'a \<Rightarrow> bool) \<Rightarrow> bool" where
  "WCR R \<longleftrightarrow> (\<forall>a b c. R a b \<longrightarrow> R a c \<longrightarrow> joinable R b c)"

definition SN :: "('a \<Rightarrow> 'a \<Rightarrow> bool) \<Rightarrow> bool" where
  "SN R \<longleftrightarrow> wfp (\<lambda>b a. R a b)"

definition normal :: "('a \<Rightarrow> 'a \<Rightarrow> bool) \<Rightarrow> 'a \<Rightarrow> bool" where
  "normal R a \<longleftrightarrow> (\<nexists>b. R a b)"

definition diamond :: "('a \<Rightarrow> 'a \<Rightarrow> bool) \<Rightarrow> bool" where
  "diamond R \<longleftrightarrow> (\<forall>a b c. R a b \<longrightarrow> R a c \<longrightarrow> (\<exists>d. R b d \<and> R c d))"

subsection \<open>Basic facts\<close>

lemma joinable_refl [simp]: "joinable R a a"
  by (auto simp: joinable_def)

lemma joinable_sym: "joinable R a b \<Longrightarrow> joinable R b a"
  by (auto simp: joinable_def)

lemma joinableI: "R\<^sup>*\<^sup>* a c \<Longrightarrow> R\<^sup>*\<^sup>* b c \<Longrightarrow> joinable R a b"
  by (auto simp: joinable_def)

lemma joinableE:
  assumes "joinable R a b"
  obtains c where "R\<^sup>*\<^sup>* a c" "R\<^sup>*\<^sup>* b c"
  using assms by (auto simp: joinable_def)

lemma CRI: "(\<And>a b c. R\<^sup>*\<^sup>* a b \<Longrightarrow> R\<^sup>*\<^sup>* a c \<Longrightarrow> joinable R b c) \<Longrightarrow> CR R"
  by (auto simp: CR_def)

lemma CRD: "CR R \<Longrightarrow> R\<^sup>*\<^sup>* a b \<Longrightarrow> R\<^sup>*\<^sup>* a c \<Longrightarrow> joinable R b c"
  by (auto simp: CR_def)

lemma CR_imp_WCR: "CR R \<Longrightarrow> WCR R"
  by (auto simp: CR_def WCR_def)

lemma normalI: "(\<And>b. \<not> R a b) \<Longrightarrow> normal R a"
  by (auto simp: normal_def)

lemma normalD: "normal R a \<Longrightarrow> \<not> R a b"
  by (auto simp: normal_def)

lemma normal_rtranclp: "normal R a \<Longrightarrow> R\<^sup>*\<^sup>* a b \<Longrightarrow> b = a"
  by (erule converse_rtranclpE) (auto simp: normal_def)

lemma SN_induct [consumes 1, case_names step]:
  assumes "SN R" and "\<And>a. (\<And>b. R a b \<Longrightarrow> P b) \<Longrightarrow> P a"
  shows "P a"
  using assms(1) unfolding SN_def by (rule wfp_induct_rule) (rule assms(2))

lemma SN_by_measure:
  assumes "\<And>a b. R a b \<Longrightarrow> f b < (f a :: nat)"
  shows "SN R"
  unfolding SN_def
proof (rule wfp_if_convertible_to_nat)
  fix x y
  assume "R y x"
  then show "f x < f y" by (rule assms)
qed

subsection \<open>Newman's lemma\<close>

theorem Newman:
  assumes sn: "SN R" and wcr: "WCR R"
  shows "CR R"
proof -
  have "\<forall>b c. R\<^sup>*\<^sup>* a b \<longrightarrow> R\<^sup>*\<^sup>* a c \<longrightarrow> joinable R b c" for a
    using sn
  proof (induction a rule: SN_induct)
    case (step a)
    show ?case
    proof (intro allI impI)
      fix b c
      assume ab: "R\<^sup>*\<^sup>* a b" and ac: "R\<^sup>*\<^sup>* a c"
      show "joinable R b c"
      proof (cases "a = b \<or> a = c")
        case True
        then show ?thesis
          using ab ac by (auto simp: joinable_def)
      next
        case False
        then have "a \<noteq> b" "a \<noteq> c" by auto
        obtain b1 where ab1: "R a b1" and b1b: "R\<^sup>*\<^sup>* b1 b"
          using ab \<open>a \<noteq> b\<close> by (auto elim: converse_rtranclpE)
        obtain c1 where ac1: "R a c1" and c1c: "R\<^sup>*\<^sup>* c1 c"
          using ac \<open>a \<noteq> c\<close> by (auto elim: converse_rtranclpE)
        obtain d where b1d: "R\<^sup>*\<^sup>* b1 d" and c1d: "R\<^sup>*\<^sup>* c1 d"
          using wcr ab1 ac1 unfolding WCR_def joinable_def by blast
        obtain e where be: "R\<^sup>*\<^sup>* b e" and de: "R\<^sup>*\<^sup>* d e"
          using step.IH[OF ab1] b1b b1d unfolding joinable_def by blast
        have c1e: "R\<^sup>*\<^sup>* c1 e"
          using c1d de by (rule rtranclp_trans)
        obtain f where ef: "R\<^sup>*\<^sup>* e f" and cf: "R\<^sup>*\<^sup>* c f"
          using step.IH[OF ac1] c1e c1c unfolding joinable_def by blast
        have "R\<^sup>*\<^sup>* b f"
          using be ef by (rule rtranclp_trans)
        then show ?thesis
          using cf by (rule joinableI)
      qed
    qed
  qed
  then show ?thesis
    by (auto intro: CRI)
qed

subsection \<open>Confluence from the diamond property\<close>

lemma diamond_strip:
  assumes dia: "diamond R" and "R\<^sup>*\<^sup>* a c" and "R a b"
  shows "\<exists>d. R\<^sup>*\<^sup>* b d \<and> R c d"
  using assms(2,3)
proof (induction arbitrary: b rule: rtranclp_induct)
  case base
  then show ?case by auto
next
  case (step c' c)
  obtain d' where "R\<^sup>*\<^sup>* b d'" "R c' d'"
    using step.IH[OF step.prems] by auto
  moreover obtain d where "R d' d" "R c d"
    using dia \<open>R c' d'\<close> step.hyps(2) unfolding diamond_def by blast
  ultimately show ?case
    by (auto intro: rtranclp.rtrancl_into_rtrancl)
qed

theorem diamond_imp_CR:
  assumes dia: "diamond R"
  shows "CR R"
proof (rule CRI)
  fix a b c
  assume "R\<^sup>*\<^sup>* a b" "R\<^sup>*\<^sup>* a c"
  then show "joinable R b c"
  proof (induction arbitrary: c rule: rtranclp_induct)
    case base
    then show ?case by (auto simp: joinable_def)
  next
    case (step b' b)
    obtain e where b'e: "R\<^sup>*\<^sup>* b' e" and ce: "R\<^sup>*\<^sup>* c e"
      using step.IH[OF step.prems] by (auto simp: joinable_def)
    obtain d where "R\<^sup>*\<^sup>* b d" "R e d"
      using diamond_strip[OF dia b'e step.hyps(2)] by auto
    then show ?case
      using ce by (auto simp: joinable_def intro: rtranclp.rtrancl_into_rtrancl)
  qed
qed

lemma rtranclp_between:
  assumes "\<And>a b. R a b \<Longrightarrow> S a b" and "\<And>a b. S a b \<Longrightarrow> R\<^sup>*\<^sup>* a b"
  shows "S\<^sup>*\<^sup>* a b \<longleftrightarrow> R\<^sup>*\<^sup>* a b"
proof
  assume "S\<^sup>*\<^sup>* a b"
  then show "R\<^sup>*\<^sup>* a b"
    by induction (auto intro: rtranclp_trans assms(2))
next
  assume "R\<^sup>*\<^sup>* a b"
  then show "S\<^sup>*\<^sup>* a b"
    by induction (auto intro: rtranclp.rtrancl_into_rtrancl assms(1))
qed

theorem CR_if_diamond_between:
  assumes "diamond S" and "\<And>a b. R a b \<Longrightarrow> S a b" and "\<And>a b. S a b \<Longrightarrow> R\<^sup>*\<^sup>* a b"
  shows "CR R"
proof -
  have eq: "S\<^sup>*\<^sup>* a b \<longleftrightarrow> R\<^sup>*\<^sup>* a b" for a b
    using rtranclp_between[of R S] assms(2,3) by blast
  have "CR S"
    using assms(1) by (rule diamond_imp_CR)
  then show ?thesis
    unfolding CR_def joinable_def eq .
qed

subsection \<open>Church--Rosser property\<close>

theorem CR_conversion:
  assumes cr: "CR R" and "equivclp R a b"
  shows "joinable R a b"
  using assms(2)
proof (induction rule: equivclp_induct)
  case base
  then show ?case by simp
next
  case (step b' b)
  obtain c where ac: "R\<^sup>*\<^sup>* a c" and b'c: "R\<^sup>*\<^sup>* b' c"
    using step.IH by (auto simp: joinable_def)
  from step.hyps(2) show ?case
  proof
    assume "R b' b"
    then obtain d where "R\<^sup>*\<^sup>* c d" "R\<^sup>*\<^sup>* b d"
      using CRD[OF cr b'c] by (auto simp: joinable_def)
    then show ?thesis
      using ac by (auto simp: joinable_def intro: rtranclp_trans)
  next
    assume "R b b'"
    then have "R\<^sup>*\<^sup>* b c"
      using b'c by (auto intro: converse_rtranclp_into_rtranclp)
    then show ?thesis
      using ac by (auto simp: joinable_def)
  qed
qed

corollary CR_conversion_normal:
  assumes "CR R" "equivclp R a b" "normal R a" "normal R b"
  shows "a = b"
proof -
  obtain c where "R\<^sup>*\<^sup>* a c" "R\<^sup>*\<^sup>* b c"
    using CR_conversion[OF assms(1,2)] by (auto simp: joinable_def)
  then show ?thesis
    using normal_rtranclp assms(3,4) by metis
qed

subsection \<open>Normal forms\<close>

lemma SN_normal_exists:
  assumes "SN R"
  shows "\<exists>b. R\<^sup>*\<^sup>* a b \<and> normal R b"
  using assms
proof (induction a rule: SN_induct)
  case (step a)
  show ?case
  proof (cases "normal R a")
    case True
    then show ?thesis by auto
  next
    case False
    then obtain a' where "R a a'"
      by (auto simp: normal_def)
    then obtain b where "R\<^sup>*\<^sup>* a' b" "normal R b"
      using step.IH by blast
    then show ?thesis
      using \<open>R a a'\<close> by (auto intro: converse_rtranclp_into_rtranclp)
  qed
qed

lemma CR_normal_unique:
  assumes "CR R" "R\<^sup>*\<^sup>* a b" "R\<^sup>*\<^sup>* a c" "normal R b" "normal R c"
  shows "b = c"
proof -
  obtain d where "R\<^sup>*\<^sup>* b d" "R\<^sup>*\<^sup>* c d"
    using CRD[OF assms(1-3)] by (auto simp: joinable_def)
  then show ?thesis
    using normal_rtranclp assms(4,5) by metis
qed

text \<open>\<open>nf R a\<close> is the \<open>R\<close>-normal form of \<open>a\<close>, written \<open>R\<^sub>1(M)\<close> in Lemma 3.1.\<close>

definition nf :: "('a \<Rightarrow> 'a \<Rightarrow> bool) \<Rightarrow> 'a \<Rightarrow> 'a" where
  "nf R a = (THE b. R\<^sup>*\<^sup>* a b \<and> normal R b)"

lemma nf:
  assumes "CR R" "SN R"
  shows "R\<^sup>*\<^sup>* a (nf R a)" and "normal R (nf R a)"
proof -
  obtain b where b: "R\<^sup>*\<^sup>* a b" "normal R b"
    using SN_normal_exists[OF assms(2)] by blast
  have "nf R a = b"
    unfolding nf_def
  proof (rule the_equality)
    show "R\<^sup>*\<^sup>* a b \<and> normal R b"
      using b by simp
  next
    fix b'
    assume "R\<^sup>*\<^sup>* a b' \<and> normal R b'"
    then show "b' = b"
      using CR_normal_unique[OF assms(1)] b by blast
  qed
  then show "R\<^sup>*\<^sup>* a (nf R a)" and "normal R (nf R a)"
    using b by simp_all
qed

lemma nf_unique:
  assumes "CR R" "SN R" "R\<^sup>*\<^sup>* a b" "normal R b"
  shows "nf R a = b"
  using CR_normal_unique[OF assms(1) nf(1)[OF assms(1,2)] assms(3) nf(2)[OF assms(1,2)] assms(4)] .

lemma nf_normal:
  assumes "CR R" "SN R" "normal R a"
  shows "nf R a = a"
  using nf_unique[OF assms(1,2) rtranclp.rtrancl_refl assms(3)] .

lemma nf_rtranclp:
  assumes "CR R" "SN R" "R\<^sup>*\<^sup>* a b"
  shows "nf R a = nf R b"
proof -
  have "R\<^sup>*\<^sup>* a (nf R b)"
    using assms(3) nf(1)[OF assms(1,2), of b] by (rule rtranclp_trans)
  then show ?thesis
    using nf_unique[OF assms(1,2)] nf(2)[OF assms(1,2)] by blast
qed

subsection \<open>Lemma 3.1: the interpretation method\<close>

text \<open>
  Lemma 3.1 (cf. page 4 of Curien, Hardin and L\'evy).  Let \<open>R = R\<^sub>1 \<union> R\<^sub>2\<close> with \<open>R\<^sub>1\<close>
  confluent and strongly normalizing, and let \<open>R'\<close> be a relation on \<open>R\<^sub>1\<close>-normal forms
  with \<open>R' \<subseteq> R\<^sup>*\<close> and \<open>M \<rightarrow>\<^sub>R\<^sub>2 N \<Longrightarrow> R\<^sub>1(M) \<rightarrow>\<^sup>*\<^sub>R\<^sub>' R\<^sub>1(N)\<close>.  Then \<open>R'\<close> is confluent if and only
  if \<open>R\<close> is confluent.
\<close>

theorem interpretation_method:
  fixes R1 R2 R' :: "'a \<Rightarrow> 'a \<Rightarrow> bool"
  assumes cr1: "CR R1" and sn1: "SN R1"
    and R'_normal: "\<And>a b. R' a b \<Longrightarrow> normal R1 a \<and> normal R1 b"
    and R'_sub: "\<And>a b. R' a b \<Longrightarrow> (\<lambda>a b. R1 a b \<or> R2 a b)\<^sup>*\<^sup>* a b"
    and R2_proj: "\<And>a b. R2 a b \<Longrightarrow> R'\<^sup>*\<^sup>* (nf R1 a) (nf R1 b)"
  shows "CR R' \<longleftrightarrow> CR (\<lambda>a b. R1 a b \<or> R2 a b)"
proof -
  let ?R = "\<lambda>a b. R1 a b \<or> R2 a b"
  have R1_sub: "R1\<^sup>*\<^sup>* a b \<Longrightarrow> ?R\<^sup>*\<^sup>* a b" for a b
    by (induction rule: rtranclp_induct) (auto intro: rtranclp.rtrancl_into_rtrancl)
  have R'_sub': "R'\<^sup>*\<^sup>* a b \<Longrightarrow> ?R\<^sup>*\<^sup>* a b" for a b
    by (induction rule: rtranclp_induct) (auto intro: rtranclp_trans R'_sub)
  have to_nf: "?R\<^sup>*\<^sup>* a (nf R1 a)" for a
    using R1_sub nf(1)[OF cr1 sn1] .
  have proj: "?R\<^sup>*\<^sup>* a b \<Longrightarrow> R'\<^sup>*\<^sup>* (nf R1 a) (nf R1 b)" for a b
  proof (induction rule: rtranclp_induct)
    case base
    then show ?case by simp
  next
    case (step b c)
    from step.hyps(2) have bc: "R'\<^sup>*\<^sup>* (nf R1 b) (nf R1 c)"
    proof
      assume "R1 b c"
      then have "nf R1 b = nf R1 c"
        using nf_rtranclp[OF cr1 sn1] by blast
      then show ?thesis by simp
    next
      assume "R2 b c"
      then show ?thesis by (rule R2_proj)
    qed
    show ?case
      using step.IH bc by (rule rtranclp_trans)
  qed
  have R'_steps_normal: "R'\<^sup>*\<^sup>* a b \<Longrightarrow> a \<noteq> b \<Longrightarrow> normal R1 a \<and> normal R1 b" for a b
  proof (induction rule: rtranclp_induct)
    case base
    then show ?case by simp
  next
    case (step b c)
    show ?case
    proof (cases "a = b")
      case True
      then show ?thesis using R'_normal[OF step.hyps(2)] by simp
    next
      case False
      then show ?thesis using step.IH R'_normal[OF step.hyps(2)] by simp
    qed
  qed
  show ?thesis
  proof
    assume crR': "CR R'"
    show "CR ?R"
    proof (rule CRI)
      fix a b c
      assume "?R\<^sup>*\<^sup>* a b" "?R\<^sup>*\<^sup>* a c"
      then have ab': "R'\<^sup>*\<^sup>* (nf R1 a) (nf R1 b)" and ac': "R'\<^sup>*\<^sup>* (nf R1 a) (nf R1 c)"
        using proj by blast+
      obtain d where "R'\<^sup>*\<^sup>* (nf R1 b) d" "R'\<^sup>*\<^sup>* (nf R1 c) d"
        using CRD[OF crR' ab' ac'] by (rule joinableE)
      then have "?R\<^sup>*\<^sup>* b d" "?R\<^sup>*\<^sup>* c d"
        using to_nf R'_sub' by (blast intro: rtranclp_trans)+
      then show "joinable ?R b c"
        by (rule joinableI)
    qed
  next
    assume crR: "CR ?R"
    show "CR R'"
    proof (rule CRI)
      fix a b c
      assume ab: "R'\<^sup>*\<^sup>* a b" and ac: "R'\<^sup>*\<^sup>* a c"
      show "joinable R' b c"
      proof (cases "a = b \<or> a = c")
        case True
        then show ?thesis
          using ab ac by (auto simp: joinable_def)
      next
        case False
        then have nb: "normal R1 b" and nc: "normal R1 c"
          using R'_steps_normal ab ac by blast+
        obtain d where "?R\<^sup>*\<^sup>* b d" "?R\<^sup>*\<^sup>* c d"
          using CRD[OF crR R'_sub'[OF ab] R'_sub'[OF ac]] by (auto simp: joinable_def)
        then have "R'\<^sup>*\<^sup>* (nf R1 b) (nf R1 d)" "R'\<^sup>*\<^sup>* (nf R1 c) (nf R1 d)"
          using proj by blast+
        then show ?thesis
          using nf_normal[OF cr1 sn1 nb] nf_normal[OF cr1 sn1 nc] by (auto simp: joinable_def)
      qed
    qed
  qed
qed

lemmas Lemma_3_1 = interpretation_method

end
