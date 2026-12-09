theory ARS_SN
  imports ARS "HOL-Library.Infinite_Set" "HOL-Library.Extended_Nat"
begin

section \<open>Strong normalization of an element\<close>

text \<open>
  Chapter 5 of \<^verbatim>\<open>md-restructured\<close> speaks about strongly normalizable terms: a term is
  strongly normalizable if there is no infinite reduction sequence starting from it.  This
  theory provides that notion for an arbitrary relation.  \<open>SN_at R a\<close> is defined as the
  accessible part of the converse of \<open>R\<close>, so that it comes with an induction principle
  (decision 4 of \<^verbatim>\<open>PLAN.md\<close>, 10.2).  \<open>SN_at_iff_no_chain\<close> shows that it agrees with the
  definition by infinite reduction sequences, which are functions from the natural numbers.

  The theory is not part of the paper.  It is used for \<open>\<longrightarrow>\<^sub>r\<^sub>e\<^sub>c\<^sub>o\<^sub>r\<^sub>d\<close> (theory
  \<open>Record_SN\<close>) and for \<open>\<longrightarrow>\<^sub>w\<^sub>r\<close> (theory \<open>Translation\<close>).
\<close>

definition SN_at :: "('a \<Rightarrow> 'a \<Rightarrow> bool) \<Rightarrow> 'a \<Rightarrow> bool" where
  "SN_at R a \<longleftrightarrow> Wellfounded.accp (\<lambda>b a. R a b) a"

lemma SN_atI: "(\<And>b. R a b \<Longrightarrow> SN_at R b) \<Longrightarrow> SN_at R a"
  unfolding SN_at_def by (rule accp.accI) blast

lemma SN_at_step: "SN_at R a \<Longrightarrow> R a b \<Longrightarrow> SN_at R b"
  unfolding SN_at_def by (rule accp_downward)

lemma SN_at_induct [consumes 1, case_names step]:
  assumes "SN_at R a"
    and step: "\<And>a. SN_at R a \<Longrightarrow> (\<And>b. R a b \<Longrightarrow> P b) \<Longrightarrow> P a"
  shows "P a"
proof -
  have "Wellfounded.accp (\<lambda>b a. R a b) a"
    using assms(1) by (simp add: SN_at_def)
  then show ?thesis
  proof (rule accp_induct)
    fix x
    assume acc: "Wellfounded.accp (\<lambda>b a. R a b) x" and IH: "\<forall>y. R x y \<longrightarrow> P y"
    show "P x"
    proof (rule step)
      show "SN_at R x"
        using acc by (simp add: SN_at_def)
      show "P b" if "R x b" for b
        using IH that by blast
    qed
  qed
qed

lemma SN_at_rtranclp:
  assumes "SN_at R a" and "R\<^sup>*\<^sup>* a b"
  shows "SN_at R b"
  using assms(2,1) by (induction rule: rtranclp_induct) (auto intro: SN_at_step)

lemma SN_at_tranclp:
  assumes "SN_at R a"
  shows "SN_at R\<^sup>+\<^sup>+ a"
  using assms
proof (induction rule: SN_at_induct)
  case (step a)
  show ?case
  proof (rule SN_atI)
    fix b
    assume "R\<^sup>+\<^sup>+ a b"
    then obtain c where "R a c" and "R\<^sup>*\<^sup>* c b"
      by (auto dest: tranclpD)
    from \<open>R a c\<close> have "SN_at R\<^sup>+\<^sup>+ c"
      by (rule step.IH)
    with \<open>R\<^sup>*\<^sup>* c b\<close> show "SN_at R\<^sup>+\<^sup>+ b"
      by (auto dest: rtranclpD intro: SN_at_step)
  qed
qed

lemma SN_iff_SN_at: "SN R \<longleftrightarrow> (\<forall>a. SN_at R a)"
  by (simp add: SN_def SN_at_def wfp_iff_accp)

subsection \<open>Infinite reduction sequences\<close>

lemma SN_at_no_chain:
  assumes "SN_at R a"
  shows "\<not> (\<exists>f. f 0 = a \<and> (\<forall>i. R (f i) (f (Suc i))))"
  using assms
proof (induction rule: SN_at_induct)
  case (step a)
  show ?case
  proof
    assume "\<exists>f. f 0 = a \<and> (\<forall>i. R (f i) (f (Suc i)))"
    then obtain f where f0: "f 0 = a" and f: "\<forall>i. R (f i) (f (Suc i))"
      by blast
    from f f0 have "R a (f (Suc 0))"
      by metis
    moreover have "\<exists>g. g 0 = f (Suc 0) \<and> (\<forall>i. R (g i) (g (Suc i)))"
      using f by (intro exI[of _ "\<lambda>i. f (Suc i)"]) simp
    ultimately show False
      using step.IH by blast
  qed
qed

lemma chain_if_not_SN_at:
  assumes "\<not> SN_at R a"
  shows "\<exists>f. f 0 = a \<and> (\<forall>i. R (f i) (f (Suc i)))"
proof -
  have ex: "\<exists>b. R x b \<and> \<not> SN_at R b" if "\<not> SN_at R x" for x
  proof (rule ccontr)
    assume "\<nexists>b. R x b \<and> \<not> SN_at R b"
    then have "SN_at R x"
      by (rule_tac SN_atI) blast
    with that show False
      by simp
  qed
  have "\<exists>f. \<forall>n. (\<not> SN_at R (f n) \<and> (n = 0 \<longrightarrow> f n = a)) \<and> R (f n) (f (Suc n))"
  proof (rule dependent_nat_choice[where P = "\<lambda>n x. \<not> SN_at R x \<and> (n = 0 \<longrightarrow> x = a)"
        and Q = "\<lambda>n x y. R x y"])
    show "\<exists>x. \<not> SN_at R x \<and> (0 = (0::nat) \<longrightarrow> x = a)"
      using assms by blast
    show "\<exists>y. (\<not> SN_at R y \<and> (Suc n = 0 \<longrightarrow> y = a)) \<and> R x y"
      if "\<not> SN_at R x \<and> (n = 0 \<longrightarrow> x = a)" for x n
      using ex that by blast
  qed
  then show ?thesis
    by blast
qed

theorem SN_at_iff_no_chain: "SN_at R a \<longleftrightarrow> \<not> (\<exists>f. f 0 = a \<and> (\<forall>i. R (f i) (f (Suc i))))"
  using SN_at_no_chain[of R a] chain_if_not_SN_at[of R a] by argo

subsection \<open>Transferring strong normalization\<close>

text \<open>If every step from \<open>a\<close> is mapped to a step from \<open>h a\<close>, then an infinite sequence from
  \<open>a\<close> gives one from \<open>h a\<close>.  This is the argument ``every reduction sequence from \<open>M\<close> gives
  one from \<open>\<dots>\<close>'' used in Lemmas 4.12 and 4.15 and Proposition 4.6.\<close>

lemma SN_at_map:
  assumes "SN_at S (h a)" and "\<And>a b. R a b \<Longrightarrow> S (h a) (h b)"
  shows "SN_at R a"
proof -
  have "SN_at R a" if "SN_at S x" and "h a = x" for x a
    using that
  proof (induction x arbitrary: a rule: SN_at_induct)
    case (step x)
    show ?case
    proof (rule SN_atI)
      fix b
      assume "R a b"
      then have "S x (h b)"
        using assms(2) step.prems by blast
      then show "SN_at R b"
        using step.IH by blast
    qed
  qed
  then show ?thesis
    using assms(1) by blast
qed

lemma SN_at_map_tranclp:
  assumes "SN_at S (h a)" and "\<And>a b. R a b \<Longrightarrow> S\<^sup>+\<^sup>+ (h a) (h b)"
  shows "SN_at R a"
  using SN_at_map[of "S\<^sup>+\<^sup>+" h a R] SN_at_tranclp[OF assms(1)] assms(2) by blast

text \<open>Induction on two strongly normalizable elements.  It replaces the induction on
  \<open>\<nu>(M) + \<nu>(N)\<close> in the proofs of Lemmas 4.13 and 4.15 (decision 4 of \<^verbatim>\<open>PLAN.md\<close>, 10.2).\<close>

lemma SN_at_pair_induct [consumes 2, case_names step]:
  assumes "SN_at R a" and "SN_at S b"
    and hyp: "\<And>a b. SN_at R a \<Longrightarrow> SN_at S b \<Longrightarrow> (\<And>a'. R a a' \<Longrightarrow> P a' b) \<Longrightarrow>
      (\<And>b'. S b b' \<Longrightarrow> P a b') \<Longrightarrow> P a b"
  shows "P a b"
  using assms(1,2)
proof (induction a arbitrary: b rule: SN_at_induct)
  case (step a)
  note outer_hyps = step.hyps and outer_IH = step.IH
  from \<open>SN_at S b\<close> show ?case
  proof (induction b rule: SN_at_induct)
    case (step b)
    show ?case
    proof (rule hyp)
      show "SN_at R a"
        by (rule outer_hyps)
      show "SN_at S b"
        by (rule step.hyps)
      show "P a' b" if "R a a'" for a'
        using outer_IH[OF that step.hyps] .
      show "P a b'" if "S b b'" for b'
        using step.IH[OF that] .
    qed
  qed
qed

subsection \<open>Sequences with infinitely many proper steps\<close>

text \<open>If \<open>g 0, g 1, \<dots>\<close> is connected by \<open>R\<^sup>*\<^sup>*\<close> and infinitely many of the connections are
  \<open>R\<^sup>+\<^sup>+\<close>, then \<open>g 0\<close> is not strongly normalizable.  This is the last step of the proof of
  Theorem 4.23.\<close>

lemma chain_rtranclp:
  assumes "\<And>i. R\<^sup>*\<^sup>* (g i) (g (Suc i))" and "i \<le> j"
  shows "R\<^sup>*\<^sup>* (g i) (g j)"
  using assms(2)
proof (induction j)
  case 0
  then show ?case by simp
next
  case (Suc j)
  show ?case
  proof (cases "i = Suc j")
    case False
    with Suc have "R\<^sup>*\<^sup>* (g i) (g j)"
      by simp
    then show ?thesis
      using assms(1)[of j] by (rule rtranclp_trans)
  qed simp
qed

theorem not_SN_at_if_infinitely_many_steps:
  assumes steps: "\<And>i. R\<^sup>*\<^sup>* (g i) (g (Suc i))"
    and inf: "infinite {i. R\<^sup>+\<^sup>+ (g i) (g (Suc i))}"
  shows "\<not> SN_at R (g 0)"
proof
  assume "SN_at R (g 0)"
  then have "SN_at R\<^sup>+\<^sup>+ (g 0)"
    by (rule SN_at_tranclp)
  moreover have "False" if "SN_at R\<^sup>+\<^sup>+ x" and "g i = x" for x i
    using that
  proof (induction x arbitrary: i rule: SN_at_induct)
    case (step x)
    obtain j where "i \<le> j" and j: "R\<^sup>+\<^sup>+ (g j) (g (Suc j))"
      using inf by (auto simp: infinite_nat_iff_unbounded_le)
    then have "R\<^sup>*\<^sup>* x (g j)"
      using chain_rtranclp[of R g, OF steps] step.prems by blast
    then have "R\<^sup>+\<^sup>+ x (g (Suc j))"
      using j by (rule rtranclp_tranclp_tranclp)
    then show False
      using step.IH by blast
  qed
  ultimately show False
    by blast
qed

subsection \<open>Bounded reduction sequences\<close>

text \<open>For a finitely branching relation, an element is strongly normalizable if and only if
  the lengths of the reduction sequences from it are bounded.  This is König's lemma in the
  form needed for Lemma 4.11.\<close>

lemma SN_at_if_bounded:
  assumes "\<And>n b. (R ^^ n) a b \<Longrightarrow> n \<le> k"
  shows "SN_at R a"
proof (rule ccontr)
  assume "\<not> SN_at R a"
  then obtain f where f0: "f 0 = a" and f: "\<And>i. R (f i) (f (Suc i))"
    using chain_if_not_SN_at[of R a] by blast
  have steps: "(R ^^ n) a (f n)" for n
  proof (induction n)
    case 0
    show ?case
      using f0 by simp
  next
    case (Suc n)
    show ?case
      using Suc.IH f[of n] by (rule relpowp_Suc_I)
  qed
  from assms[OF steps[of "Suc k"]] show False
    by simp
qed

lemma bounded_if_SN_at:
  assumes fin: "\<And>x. finite {y. R x y}" and "SN_at R a"
  shows "\<exists>k. \<forall>n b. (R ^^ n) a b \<longrightarrow> n \<le> k"
  using assms(2)
proof (induction rule: SN_at_induct)
  case (step a)
  then have "\<forall>b \<in> {b. R a b}. \<exists>k. \<forall>n c. (R ^^ n) b c \<longrightarrow> n \<le> k"
    by blast
  then obtain kf where kf: "\<And>b n c. R a b \<Longrightarrow> (R ^^ n) b c \<Longrightarrow> n \<le> kf b"
    by (metis mem_Collect_eq)
  define K where "K = Max (insert 0 (kf ` {b. R a b}))"
  have K: "kf b \<le> K" if "R a b" for b
    unfolding K_def using fin[of a] that by (intro Max_ge) auto
  have "n \<le> Suc K" if steps: "(R ^^ n) a c" for n c
  proof (cases n)
    case (Suc m)
    from steps have "(R ^^ Suc m) a c"
      by (simp only: Suc)
    then obtain b where "R a b" and "(R ^^ m) b c"
      by (blast dest: relpowp_Suc_D2)
    then have "m \<le> kf b"
      by (rule kf)
    with K[OF \<open>R a b\<close>] Suc show ?thesis
      by simp
  qed simp
  then show ?case
    by blast
qed

theorem SN_at_iff_bounded:
  assumes "\<And>x. finite {y. R x y}"
  shows "SN_at R a \<longleftrightarrow> (\<exists>k. \<forall>n b. (R ^^ n) a b \<longrightarrow> n \<le> k)"
proof
  assume "SN_at R a"
  then show "\<exists>k. \<forall>n b. (R ^^ n) a b \<longrightarrow> n \<le> k"
    by (rule bounded_if_SN_at[OF assms])
next
  assume "\<exists>k. \<forall>n b. (R ^^ n) a b \<longrightarrow> n \<le> k"
  then obtain k where "\<And>n b. (R ^^ n) a b \<Longrightarrow> n \<le> k"
    by blast
  then show "SN_at R a"
    by (rule SN_at_if_bounded)
qed

lemma SUP_enat_less_infinity_iff:
  "(SUP n \<in> S. enat n) < \<infinity> \<longleftrightarrow> (\<exists>k. \<forall>n \<in> S. n \<le> k)"
proof
  assume "(SUP n \<in> S. enat n) < \<infinity>"
  then obtain k where k: "(SUP n \<in> S. enat n) = enat k"
    by (auto elim: less_infinityE)
  have "n \<le> k" if "n \<in> S" for n
  proof -
    have "enat n \<le> (SUP n \<in> S. enat n)"
      using that by (rule SUP_upper)
    then show ?thesis
      using k by simp
  qed
  then show "\<exists>k. \<forall>n \<in> S. n \<le> k"
    by blast
next
  assume "\<exists>k. \<forall>n \<in> S. n \<le> k"
  then obtain k where "\<And>n. n \<in> S \<Longrightarrow> n \<le> k"
    by blast
  then have "(SUP n \<in> S. enat n) \<le> enat k"
    by (intro SUP_least) simp
  then show "(SUP n \<in> S. enat n) < \<infinity>"
    by (rule le_less_trans) simp
qed

end
