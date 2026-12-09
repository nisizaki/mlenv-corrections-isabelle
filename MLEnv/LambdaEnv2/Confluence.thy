theory Confluence
  imports Sigma
begin

section \<open>Confluence of weak reduction (Chapter 3)\<close>

text \<open>
  Definitions 3.2, 3.8 and 3.12, Lemmas 3.6 and 3.9--3.15, Theorem 3.16 and Remark 3.16.1 of
  \<^verbatim>\<open>md-restructured/3.md\<close>.  Lemma 3.1 is in the theory \<open>ARS\<close>; Lemmas 3.3--3.5 and 3.7
  are in the theory \<open>Sigma\<close>.

  The \<open>\<sigma>\<close>-normal form \<open>\<sigma>(M)\<close> of the paper is \<open>snf M\<close>.  In this theory the equation
  \<open>snf (Comp M N) = comp_nf (snf M) (snf N)\<close> is not a simplification rule, so that terms
  such as \<open>\<sigma>((\<lambda>x.U')\<circ>V')\<close> stay folded as in the paper.  It is used explicitly under the
  name \<open>snf_Comp\<close>.  For \<open>\<sigma>\<close>-normal \<open>U\<close> and \<open>V\<close>, \<open>\<sigma>(U\<circ>V)\<close> is \<open>comp_nf U V\<close>
  (\<open>snf_Comp_NF\<close>).
\<close>

lemmas snf_Comp = snf.simps(6)
declare snf_Comp [simp del]

lemma snf_Comp_Lam: "NF U \<Longrightarrow> NF V \<Longrightarrow> snf (Comp (Lam x U) V) = comp_nf (Lam x U) V"
  by (simp add: snf_Comp snf_NF)

lemma snf_Comp_Var: "NF W \<Longrightarrow> snf (Comp (Var x) W) = var_nf x W"
  by (simp add: snf_Comp snf_NF)

lemma snf_Comp_Extn:
  "NF U \<Longrightarrow> NF V \<Longrightarrow> NF W \<Longrightarrow> snf (Comp U (Extn V x W)) = comp_nf U (Extn V x W)"
  by (simp add: snf_Comp snf_NF)

subsection \<open>Auxiliary facts on \<open>\<rightarrow>\<^sub>\<beta>\<close> and on reflexive transitive closures\<close>

inductive_cases bet_VarE [elim!]: "Var x \<rightarrow>\<^sub>\<beta> N"
inductive_cases bet_IdE [elim!]: "Id \<rightarrow>\<^sub>\<beta> N"
inductive_cases bet_ExtnE: "Extn M1 x M2 \<rightarrow>\<^sub>\<beta> N"

lemma steps_map1:
  assumes "R\<^sup>*\<^sup>* a b" and st: "\<And>a b. R a b \<Longrightarrow> S (f a) (f b)"
  shows "S\<^sup>*\<^sup>* (f a) (f b)"
  using assms(1)
proof (induction rule: rtranclp_induct)
  case base
  show ?case by (rule rtranclp.rtrancl_refl)
next
  case (step y z)
  from step.IH st[OF step.hyps(2)] show ?case by (rule rtranclp.rtrancl_into_rtrancl)
qed

lemma steps_map:
  assumes "R\<^sup>*\<^sup>* a b" and st: "\<And>a b. R a b \<Longrightarrow> S\<^sup>*\<^sup>* (f a) (f b)"
  shows "S\<^sup>*\<^sup>* (f a) (f b)"
  using assms(1)
proof (induction rule: rtranclp_induct)
  case base
  show ?case by (rule rtranclp.rtrancl_refl)
next
  case (step y z)
  from step.IH st[OF step.hyps(2)] show ?case by (rule rtranclp_trans)
qed

subsection \<open>Definition 3.2: the relation \<open>\<longrightarrow>\<^sub>\<beta>\<^sub>/\<^sub>\<sigma>\<close>\<close>

text \<open>\<open>U \<rightarrow>\<^sub>\<beta>\<^sub>\<sigma> V\<close> is \<open>U \<longrightarrow>\<^sub>\<beta>\<^sub>/\<^sub>\<sigma> V\<close>: \<open>U\<close> and \<open>V\<close> are \<open>\<sigma>\<close>-normal and
  \<open>U \<longrightarrow>\<^sub>\<beta> N \<longrightarrow>\<^sub>\<sigma>\<^sup>* V\<close> for some \<open>N\<close>.\<close>

definition beta_sigma :: "trm \<Rightarrow> trm \<Rightarrow> bool" (infix "\<rightarrow>\<^sub>\<beta>\<^sub>\<sigma>" 50) where
  "U \<rightarrow>\<^sub>\<beta>\<^sub>\<sigma> V \<longleftrightarrow> normal sig U \<and> normal sig V \<and> (\<exists>N. U \<rightarrow>\<^sub>\<beta> N \<and> N \<rightarrow>\<^sub>\<sigma>\<^sup>* V)"

abbreviation beta_sigma_steps :: "trm \<Rightarrow> trm \<Rightarrow> bool" (infix "\<rightarrow>\<^sub>\<beta>\<^sub>\<sigma>\<^sup>*" 50) where
  "U \<rightarrow>\<^sub>\<beta>\<^sub>\<sigma>\<^sup>* V \<equiv> beta_sigma\<^sup>*\<^sup>* U V"

lemmas Definition_3_2 = beta_sigma_def

text \<open>As Definition 3.2 says, \<open>V\<close> is then the \<open>\<sigma>\<close>-normal form of \<open>N\<close>.\<close>

lemma beta_sigma_snf: "U \<rightarrow>\<^sub>\<beta>\<^sub>\<sigma> V \<longleftrightarrow> NF U \<and> (\<exists>N. U \<rightarrow>\<^sub>\<beta> N \<and> V = snf N)"
proof
  assume "U \<rightarrow>\<^sub>\<beta>\<^sub>\<sigma> V"
  then obtain N where U: "normal sig U" and V: "normal sig V" and UN: "U \<rightarrow>\<^sub>\<beta> N"
    and NV: "N \<rightarrow>\<^sub>\<sigma>\<^sup>* V"
    unfolding beta_sigma_def by blast
  have "NF U" using U by (simp add: NF_iff_normal)
  moreover have "V = snf N" using NV V by (rule sig_steps_normal_eq_snf)
  ultimately show "NF U \<and> (\<exists>N. U \<rightarrow>\<^sub>\<beta> N \<and> V = snf N)" using UN by blast
next
  assume "NF U \<and> (\<exists>N. U \<rightarrow>\<^sub>\<beta> N \<and> V = snf N)"
  then obtain N where U: "NF U" and UN: "U \<rightarrow>\<^sub>\<beta> N" and V: "V = snf N" by blast
  have "normal sig U" using U by (simp add: NF_iff_normal)
  moreover have "NF V" using V by (simp add: NF_snf)
  then have "normal sig V" by (simp add: NF_iff_normal)
  moreover have "N \<rightarrow>\<^sub>\<sigma>\<^sup>* V" using V by (simp add: sig_steps_snf)
  ultimately show "U \<rightarrow>\<^sub>\<beta>\<^sub>\<sigma> V" unfolding beta_sigma_def using UN by blast
qed

lemma beta_sigmaI: "NF U \<Longrightarrow> U \<rightarrow>\<^sub>\<beta> N \<Longrightarrow> V = snf N \<Longrightarrow> U \<rightarrow>\<^sub>\<beta>\<^sub>\<sigma> V"
  unfolding beta_sigma_snf by blast

lemma beta_sigmaE:
  assumes "U \<rightarrow>\<^sub>\<beta>\<^sub>\<sigma> V"
  obtains N where "NF U" "U \<rightarrow>\<^sub>\<beta> N" "V = snf N"
  using assms unfolding beta_sigma_snf by blast

lemma beta_sigma_NF: "U \<rightarrow>\<^sub>\<beta>\<^sub>\<sigma> V \<Longrightarrow> NF U \<and> NF V"
  by (auto elim: beta_sigmaE simp: NF_snf)

lemma beta_sigma_steps_NF: "U \<rightarrow>\<^sub>\<beta>\<^sub>\<sigma>\<^sup>* V \<Longrightarrow> NF U \<Longrightarrow> NF V"
  by (induction rule: rtranclp_induct) (auto dest: beta_sigma_NF)

subsection \<open>Definition 3.8: parallel reduction\<close>

text \<open>
  \<open>U \<Rrightarrow>\<^sub>p\<^sub>a\<^sub>r V\<close> is \<open>U \<Longrightarrow>\<^sub>p\<^sub>a\<^sub>r V\<close> of the paper; the rule names are those of the paper.
  The right-hand sides of ParLamComp, ParVarComp, ParBeta1 and ParBeta2 are
  \<open>\<sigma>\<close>-normalized, as in the revised definition.
\<close>

inductive par :: "trm \<Rightarrow> trm \<Rightarrow> bool" (infix "\<Rrightarrow>\<^sub>p\<^sub>a\<^sub>r" 50) where
  ParVar: "Var x \<Rrightarrow>\<^sub>p\<^sub>a\<^sub>r Var x"
| ParLam: "U \<Rrightarrow>\<^sub>p\<^sub>a\<^sub>r U' \<Longrightarrow> Lam x U \<Rrightarrow>\<^sub>p\<^sub>a\<^sub>r Lam x U'"
| ParApp: "U \<Rrightarrow>\<^sub>p\<^sub>a\<^sub>r U' \<Longrightarrow> V \<Rrightarrow>\<^sub>p\<^sub>a\<^sub>r V' \<Longrightarrow> App U V \<Rrightarrow>\<^sub>p\<^sub>a\<^sub>r App U' V'"
| ParId: "Id \<Rrightarrow>\<^sub>p\<^sub>a\<^sub>r Id"
| ParExtn: "U \<Rrightarrow>\<^sub>p\<^sub>a\<^sub>r U' \<Longrightarrow> V \<Rrightarrow>\<^sub>p\<^sub>a\<^sub>r V' \<Longrightarrow> Extn U x V \<Rrightarrow>\<^sub>p\<^sub>a\<^sub>r Extn U' x V'"
| ParLamComp: "U \<Rrightarrow>\<^sub>p\<^sub>a\<^sub>r U' \<Longrightarrow> V \<Rrightarrow>\<^sub>p\<^sub>a\<^sub>r V' \<Longrightarrow> V \<noteq> Id \<Longrightarrow>
    Comp (Lam x U) V \<Rrightarrow>\<^sub>p\<^sub>a\<^sub>r snf (Comp (Lam x U') V')"
| ParVarComp: "W \<Rrightarrow>\<^sub>p\<^sub>a\<^sub>r W' \<Longrightarrow> W \<noteq> Id \<Longrightarrow> \<not> is_extn W \<Longrightarrow>
    Comp (Var x) W \<Rrightarrow>\<^sub>p\<^sub>a\<^sub>r snf (Comp (Var x) W')"
| ParBeta1: "U \<Rrightarrow>\<^sub>p\<^sub>a\<^sub>r U' \<Longrightarrow> V \<Rrightarrow>\<^sub>p\<^sub>a\<^sub>r V' \<Longrightarrow>
    App (Lam x U) V \<Rrightarrow>\<^sub>p\<^sub>a\<^sub>r snf (Comp U' (Extn V' x Id))"
| ParBeta2: "W \<noteq> Id \<Longrightarrow> U \<Rrightarrow>\<^sub>p\<^sub>a\<^sub>r U' \<Longrightarrow> V \<Rrightarrow>\<^sub>p\<^sub>a\<^sub>r V' \<Longrightarrow> W \<Rrightarrow>\<^sub>p\<^sub>a\<^sub>r W' \<Longrightarrow>
    App (Comp (Lam x U) W) V \<Rrightarrow>\<^sub>p\<^sub>a\<^sub>r snf (Comp U' (Extn V' x W'))"

lemmas Definition_3_8 = par.intros

text \<open>The remark after Definition 3.8: \<open>\<sigma>((\<lambda>x.U')\<circ>V')\<close> is \<open>(\<lambda>x.U')\<circ>V'\<close> if \<open>V' \<noteq> id\<close>, and
  \<open>\<lambda>x.U'\<close> if \<open>V' = id\<close>.\<close>

lemma snf_Comp_Lam_cases:
  "NF U' \<Longrightarrow> NF V' \<Longrightarrow>
    snf (Comp (Lam x U') V') = (if V' = Id then Lam x U' else Comp (Lam x U') V')"
  by (simp add: snf_Comp_Lam)

inductive_cases par_VarE [elim!]: "Var x \<Rrightarrow>\<^sub>p\<^sub>a\<^sub>r V"
inductive_cases par_IdE [elim!]: "Id \<Rrightarrow>\<^sub>p\<^sub>a\<^sub>r V"
inductive_cases par_LamE [elim!]: "Lam x U \<Rrightarrow>\<^sub>p\<^sub>a\<^sub>r V"
inductive_cases par_ExtnE [elim!]: "Extn U x W \<Rrightarrow>\<^sub>p\<^sub>a\<^sub>r V"
inductive_cases par_CompLamE: "Comp (Lam x U) W \<Rrightarrow>\<^sub>p\<^sub>a\<^sub>r V"

subsection \<open>Lemmas 3.9 and 3.10\<close>

text \<open>The paper states Lemmas 3.9 and 3.10 for \<open>\<sigma>\<close>-normal terms (\<open>normal sig\<close>).  We first
  prove them for the grammar \<open>NF\<close> of Lemma 3.7, which is the form used in the proofs, and
  then derive the statements of the paper by Lemma 3.7.\<close>

theorem par_NF: "U \<Rrightarrow>\<^sub>p\<^sub>a\<^sub>r V \<Longrightarrow> NF U \<and> NF V"
  by (induction rule: par.induct) (auto intro: NF.intros NF_snf)

theorem par_normal:
  assumes "U \<Rrightarrow>\<^sub>p\<^sub>a\<^sub>r V"
  shows "normal sig U \<and> normal sig V"
  using par_NF[OF assms] by (simp add: NF_iff_normal)

lemmas Lemma_3_9 = par_normal

lemma par_NF1: "U \<Rrightarrow>\<^sub>p\<^sub>a\<^sub>r V \<Longrightarrow> NF U"
  using par_NF by blast

lemma par_NF2: "U \<Rrightarrow>\<^sub>p\<^sub>a\<^sub>r V \<Longrightarrow> NF V"
  using par_NF by blast

theorem par_refl: "NF U \<Longrightarrow> U \<Rrightarrow>\<^sub>p\<^sub>a\<^sub>r U"
proof (induction rule: NF.induct)
  case (NF_LamComp U1 U2 x)
  have eq: "snf (Comp (Lam x U1) U2) = Comp (Lam x U1) U2"
    using NF_LamComp.hyps by (simp add: snf_NF NF.NF_LamComp)
  have "Comp (Lam x U1) U2 \<Rrightarrow>\<^sub>p\<^sub>a\<^sub>r snf (Comp (Lam x U1) U2)"
    using NF_LamComp.IH NF_LamComp.hyps(3) by (rule par.ParLamComp)
  then show ?case unfolding eq .
next
  case (NF_VarComp W x)
  have eq: "snf (Comp (Var x) W) = Comp (Var x) W"
    using NF_VarComp.hyps by (simp add: snf_NF NF.NF_VarComp)
  have "Comp (Var x) W \<Rrightarrow>\<^sub>p\<^sub>a\<^sub>r snf (Comp (Var x) W)"
    using NF_VarComp.IH NF_VarComp.hyps(2,3) by (rule par.ParVarComp)
  then show ?case unfolding eq .
qed (auto intro: par.ParVar par.ParLam par.ParApp par.ParId par.ParExtn)

theorem par_refl_normal: "normal sig U \<Longrightarrow> U \<Rrightarrow>\<^sub>p\<^sub>a\<^sub>r U"
  by (rule par_refl) (simp add: NF_iff_normal)

lemmas Lemma_3_10 = par_refl_normal

text \<open>An induction rule for \<open>\<Rrightarrow>\<^sub>p\<^sub>a\<^sub>r\<close> in which the normalized right-hand sides are written
  with \<open>comp_nf\<close> and \<open>var_nf\<close> (by Lemma 3.9 the arguments are \<open>\<sigma>\<close>-normal).\<close>

lemma par_induct_nf [consumes 1, case_names ParVar ParLam ParApp ParId ParExtn ParLamComp
    ParVarComp ParBeta1 ParBeta2]:
  assumes "U \<Rrightarrow>\<^sub>p\<^sub>a\<^sub>r V"
    and var: "\<And>x. P (Var x) (Var x)"
    and lam: "\<And>U U' x. U \<Rrightarrow>\<^sub>p\<^sub>a\<^sub>r U' \<Longrightarrow> P U U' \<Longrightarrow> P (Lam x U) (Lam x U')"
    and app: "\<And>U U' V V'. U \<Rrightarrow>\<^sub>p\<^sub>a\<^sub>r U' \<Longrightarrow> P U U' \<Longrightarrow> V \<Rrightarrow>\<^sub>p\<^sub>a\<^sub>r V' \<Longrightarrow> P V V' \<Longrightarrow>
      P (App U V) (App U' V')"
    and id: "P Id Id"
    and extn: "\<And>U U' V V' x. U \<Rrightarrow>\<^sub>p\<^sub>a\<^sub>r U' \<Longrightarrow> P U U' \<Longrightarrow> V \<Rrightarrow>\<^sub>p\<^sub>a\<^sub>r V' \<Longrightarrow> P V V' \<Longrightarrow>
      P (Extn U x V) (Extn U' x V')"
    and lamcomp: "\<And>U U' V V' x. U \<Rrightarrow>\<^sub>p\<^sub>a\<^sub>r U' \<Longrightarrow> P U U' \<Longrightarrow> V \<Rrightarrow>\<^sub>p\<^sub>a\<^sub>r V' \<Longrightarrow> P V V' \<Longrightarrow>
      V \<noteq> Id \<Longrightarrow> P (Comp (Lam x U) V) (comp_nf (Lam x U') V')"
    and varcomp: "\<And>W W' x. W \<Rrightarrow>\<^sub>p\<^sub>a\<^sub>r W' \<Longrightarrow> P W W' \<Longrightarrow> W \<noteq> Id \<Longrightarrow> \<not> is_extn W \<Longrightarrow>
      P (Comp (Var x) W) (var_nf x W')"
    and beta1: "\<And>U U' V V' x. U \<Rrightarrow>\<^sub>p\<^sub>a\<^sub>r U' \<Longrightarrow> P U U' \<Longrightarrow> V \<Rrightarrow>\<^sub>p\<^sub>a\<^sub>r V' \<Longrightarrow> P V V' \<Longrightarrow>
      P (App (Lam x U) V) (comp_nf U' (Extn V' x Id))"
    and beta2: "\<And>W U U' V V' W' x. W \<noteq> Id \<Longrightarrow> U \<Rrightarrow>\<^sub>p\<^sub>a\<^sub>r U' \<Longrightarrow> P U U' \<Longrightarrow>
      V \<Rrightarrow>\<^sub>p\<^sub>a\<^sub>r V' \<Longrightarrow> P V V' \<Longrightarrow> W \<Rrightarrow>\<^sub>p\<^sub>a\<^sub>r W' \<Longrightarrow> P W W' \<Longrightarrow>
      P (App (Comp (Lam x U) W) V) (comp_nf U' (Extn V' x W'))"
  shows "P U V"
  using assms(1)
proof (induction rule: par.induct)
  case (ParVar x)
  show ?case by (rule var)
next
  case (ParLam A A' x)
  show ?case by (rule lam[OF ParLam.hyps ParLam.IH])
next
  case (ParApp A A' B B')
  show ?case by (rule app[OF ParApp.hyps(1) ParApp.IH(1) ParApp.hyps(2) ParApp.IH(2)])
next
  case ParId
  show ?case by (rule id)
next
  case (ParExtn A A' B B' x)
  show ?case by (rule extn[OF ParExtn.hyps(1) ParExtn.IH(1) ParExtn.hyps(2) ParExtn.IH(2)])
next
  case (ParLamComp A A' B B' x)
  have "snf (Comp (Lam x A') B') = comp_nf (Lam x A') B'"
    using par_NF2[OF ParLamComp.hyps(1)] par_NF2[OF ParLamComp.hyps(2)] by (rule snf_Comp_Lam)
  moreover have "P (Comp (Lam x A) B) (comp_nf (Lam x A') B')"
    by (rule lamcomp[OF ParLamComp.hyps(1) ParLamComp.IH(1) ParLamComp.hyps(2) ParLamComp.IH(2)
          ParLamComp.hyps(3)])
  ultimately show ?case by (simp only:)
next
  case (ParVarComp A A' x)
  have "snf (Comp (Var x) A') = var_nf x A'"
    using par_NF2[OF ParVarComp.hyps(1)] by (rule snf_Comp_Var)
  moreover have "P (Comp (Var x) A) (var_nf x A')"
    by (rule varcomp[OF ParVarComp.hyps(1) ParVarComp.IH ParVarComp.hyps(2,3)])
  ultimately show ?case by (simp only:)
next
  case (ParBeta1 A A' B B' x)
  have "snf (Comp A' (Extn B' x Id)) = comp_nf A' (Extn B' x Id)"
    using par_NF2[OF ParBeta1.hyps(1)] par_NF2[OF ParBeta1.hyps(2)] NF.NF_Id
    by (rule snf_Comp_Extn)
  moreover have "P (App (Lam x A) B) (comp_nf A' (Extn B' x Id))"
    by (rule beta1[OF ParBeta1.hyps(1) ParBeta1.IH(1) ParBeta1.hyps(2) ParBeta1.IH(2)])
  ultimately show ?case by (simp only:)
next
  case (ParBeta2 C A A' B B' C' x)
  have "snf (Comp A' (Extn B' x C')) = comp_nf A' (Extn B' x C')"
    using par_NF2[OF ParBeta2.hyps(2)] par_NF2[OF ParBeta2.hyps(3)] par_NF2[OF ParBeta2.hyps(4)]
    by (rule snf_Comp_Extn)
  moreover have "P (App (Comp (Lam x A) C) B) (comp_nf A' (Extn B' x C'))"
    by (rule beta2[OF ParBeta2.hyps(1,2) ParBeta2.IH(1) ParBeta2.hyps(3) ParBeta2.IH(2)
          ParBeta2.hyps(4) ParBeta2.IH(3)])
  ultimately show ?case by (simp only:)
qed

subsection \<open>Lemma 3.11\<close>

lemma par_var_nf_other:
  assumes "W \<Rrightarrow>\<^sub>p\<^sub>a\<^sub>r W'" "W \<noteq> Id" "\<not> is_extn W"
  shows "var_nf x W \<Rrightarrow>\<^sub>p\<^sub>a\<^sub>r var_nf x W'"
proof -
  have "var_nf x W = Comp (Var x) W" using assms(2,3) by (rule var_nf_other)
  moreover have "var_nf x W' = snf (Comp (Var x) W')"
    using par_NF2[OF assms(1)] by (simp add: snf_Comp_Var)
  moreover have "Comp (Var x) W \<Rrightarrow>\<^sub>p\<^sub>a\<^sub>r snf (Comp (Var x) W')"
    using assms by (rule par.ParVarComp)
  ultimately show ?thesis by (simp only:)
qed

text \<open>The case \<open>U = x\<close> of the proof of Lemma 3.11.\<close>

lemma par_var_nf: "V \<Rrightarrow>\<^sub>p\<^sub>a\<^sub>r V' \<Longrightarrow> var_nf x V \<Rrightarrow>\<^sub>p\<^sub>a\<^sub>r var_nf x V'"
proof (induction V arbitrary: V')
  case (Var y)
  show ?case using Var.prems by (rule par_var_nf_other) simp_all
next
  case (Lam y U)
  show ?case using Lam.prems by (rule par_var_nf_other) simp_all
next
  case (App U1 U2)
  show ?case using App.prems by (rule par_var_nf_other) simp_all
next
  case Id
  then have "V' = Id" by blast
  then show ?case by (simp add: par.ParVar)
next
  case (Extn V1 y V2)
  from Extn.prems obtain V1' V2' where V': "V' = Extn V1' y V2'"
    and p1: "V1 \<Rrightarrow>\<^sub>p\<^sub>a\<^sub>r V1'" and p2: "V2 \<Rrightarrow>\<^sub>p\<^sub>a\<^sub>r V2'"
    by blast
  show ?case
  proof (cases "x = y")
    case True
    then show ?thesis using V' p1 by simp
  next
    case False
    then show ?thesis using V' Extn.IH(2)[OF p2] by simp
  qed
next
  case (Comp U1 U2)
  show ?case using Comp.prems by (rule par_var_nf_other) simp_all
qed

text \<open>The case \<open>U = \<lambda>x.U\<^sub>1\<close> of the proof of Lemma 3.11.\<close>

lemma par_comp_nf_Lam:
  assumes "U \<Rrightarrow>\<^sub>p\<^sub>a\<^sub>r U'" "V \<Rrightarrow>\<^sub>p\<^sub>a\<^sub>r V'"
  shows "comp_nf (Lam x U) V \<Rrightarrow>\<^sub>p\<^sub>a\<^sub>r comp_nf (Lam x U') V'"
proof (cases "V = Id")
  case True
  have "V' = Id" using assms(2) unfolding True by blast
  with True show ?thesis using assms(1) by (simp add: par.ParLam)
next
  case False
  have "comp_nf (Lam x U) V = Comp (Lam x U) V" using False by simp
  moreover have "comp_nf (Lam x U') V' = snf (Comp (Lam x U') V')"
    using par_NF2[OF assms(1)] par_NF2[OF assms(2)] by (simp add: snf_Comp_Lam)
  moreover have "Comp (Lam x U) V \<Rrightarrow>\<^sub>p\<^sub>a\<^sub>r snf (Comp (Lam x U') V')"
    using assms False by (rule par.ParLamComp)
  ultimately show ?thesis by (simp only:)
qed

text \<open>ParBeta1 and ParBeta2 together: \<open>\<sigma>((\<lambda>x.P)\<circ>W)\<close> is \<open>\<lambda>x.P\<close> if \<open>W = id\<close>.\<close>

lemma par_beta_nf:
  assumes "P \<Rrightarrow>\<^sub>p\<^sub>a\<^sub>r P'" "Q \<Rrightarrow>\<^sub>p\<^sub>a\<^sub>r Q'" "W \<Rrightarrow>\<^sub>p\<^sub>a\<^sub>r W'"
  shows "App (comp_nf (Lam x P) W) Q \<Rrightarrow>\<^sub>p\<^sub>a\<^sub>r comp_nf P' (Extn Q' x W')"
proof (cases "W = Id")
  case True
  have W': "W' = Id" using assms(3) unfolding True by blast
  have "comp_nf (Lam x P) W = Lam x P" using True by simp
  moreover have "comp_nf P' (Extn Q' x W') = snf (Comp P' (Extn Q' x Id))"
    using par_NF2[OF assms(1)] par_NF2[OF assms(2)] W' by (simp add: snf_Comp_Extn NF.NF_Id)
  moreover have "App (Lam x P) Q \<Rrightarrow>\<^sub>p\<^sub>a\<^sub>r snf (Comp P' (Extn Q' x Id))"
    using assms(1,2) by (rule par.ParBeta1)
  ultimately show ?thesis by (simp only:)
next
  case False
  have "comp_nf (Lam x P) W = Comp (Lam x P) W" using False by simp
  moreover have "comp_nf P' (Extn Q' x W') = snf (Comp P' (Extn Q' x W'))"
    using par_NF2[OF assms(1)] par_NF2[OF assms(2)] par_NF2[OF assms(3)]
    by (simp add: snf_Comp_Extn)
  moreover have "App (Comp (Lam x P) W) Q \<Rrightarrow>\<^sub>p\<^sub>a\<^sub>r snf (Comp P' (Extn Q' x W'))"
    using False assms by (rule par.ParBeta2)
  ultimately show ?thesis by (simp only:)
qed

text \<open>
  Lemma 3.11 with \<open>\<sigma>(U\<circ>V)\<close> written as \<open>comp_nf U V\<close>.  The paper uses induction on
  \<open>length(U\<circ>V)\<close>; here we use rule induction on \<open>U \<Rrightarrow>\<^sub>p\<^sub>a\<^sub>r U'\<close> for arbitrary \<open>V\<close> and \<open>V'\<close>.
  The case analysis is the same as in the paper.
\<close>

lemma par_comp_nf: "U \<Rrightarrow>\<^sub>p\<^sub>a\<^sub>r U' \<Longrightarrow> V \<Rrightarrow>\<^sub>p\<^sub>a\<^sub>r V' \<Longrightarrow> comp_nf U V \<Rrightarrow>\<^sub>p\<^sub>a\<^sub>r comp_nf U' V'"
proof (induction arbitrary: V V' rule: par_induct_nf)
  case (ParVar x)
  have "var_nf x V \<Rrightarrow>\<^sub>p\<^sub>a\<^sub>r var_nf x V'" using ParVar.prems by (rule par_var_nf)
  then show ?case by simp
next
  case (ParLam U U' x)
  show ?case using ParLam.hyps ParLam.prems by (rule par_comp_nf_Lam)
next
  case (ParApp U1 U1' U2 U2')
  have "comp_nf U1 V \<Rrightarrow>\<^sub>p\<^sub>a\<^sub>r comp_nf U1' V'" by (rule ParApp.IH(1)[OF ParApp.prems])
  moreover have "comp_nf U2 V \<Rrightarrow>\<^sub>p\<^sub>a\<^sub>r comp_nf U2' V'" by (rule ParApp.IH(2)[OF ParApp.prems])
  ultimately show ?case by (simp add: par.ParApp)
next
  case ParId
  then show ?case by simp
next
  case (ParExtn U1 U1' U2 U2' x)
  have "comp_nf U1 V \<Rrightarrow>\<^sub>p\<^sub>a\<^sub>r comp_nf U1' V'" by (rule ParExtn.IH(1)[OF ParExtn.prems])
  moreover have "comp_nf U2 V \<Rrightarrow>\<^sub>p\<^sub>a\<^sub>r comp_nf U2' V'" by (rule ParExtn.IH(2)[OF ParExtn.prems])
  ultimately show ?case by (simp add: par.ParExtn)
next
  case (ParLamComp P P' W W' x)
  have "comp_nf (Comp (Lam x P) W) V = comp_nf (Lam x P) (comp_nf W V)"
    by (simp only: comp_nf.simps(6))
  moreover have "comp_nf (comp_nf (Lam x P') W') V' = comp_nf (Lam x P') (comp_nf W' V')"
    by (rule comp_nf_assoc)
  moreover have "comp_nf (Lam x P) (comp_nf W V) \<Rrightarrow>\<^sub>p\<^sub>a\<^sub>r comp_nf (Lam x P') (comp_nf W' V')"
    using ParLamComp.hyps(1) ParLamComp.IH(2)[OF ParLamComp.prems] by (rule par_comp_nf_Lam)
  ultimately show ?case by (simp only:)
next
  case (ParVarComp W W' x)
  have "comp_nf (Comp (Var x) W) V = var_nf x (comp_nf W V)"
    by simp
  moreover have "comp_nf (var_nf x W') V' = var_nf x (comp_nf W' V')"
    by (rule var_nf_comp_nf)
  moreover have "var_nf x (comp_nf W V) \<Rrightarrow>\<^sub>p\<^sub>a\<^sub>r var_nf x (comp_nf W' V')"
    using ParVarComp.IH[OF ParVarComp.prems] by (rule par_var_nf)
  ultimately show ?case by (simp only:)
next
  case (ParBeta1 P P' Q Q' x)
  have "comp_nf (App (Lam x P) Q) V = App (comp_nf (Lam x P) V) (comp_nf Q V)"
    by (simp only: comp_nf.simps(3))
  moreover have "comp_nf (comp_nf P' (Extn Q' x Id)) V' = comp_nf P' (Extn (comp_nf Q' V') x V')"
    by (simp add: comp_nf_assoc)
  moreover have "App (comp_nf (Lam x P) V) (comp_nf Q V)
      \<Rrightarrow>\<^sub>p\<^sub>a\<^sub>r comp_nf P' (Extn (comp_nf Q' V') x V')"
    using ParBeta1.hyps(1) ParBeta1.IH(2)[OF ParBeta1.prems] ParBeta1.prems
    by (rule par_beta_nf)
  ultimately show ?case by (simp only:)
next
  case (ParBeta2 W P P' Q Q' W' x)
  have "comp_nf (App (Comp (Lam x P) W) Q) V
      = App (comp_nf (Lam x P) (comp_nf W V)) (comp_nf Q V)"
    by (simp only: comp_nf.simps(3,6))
  moreover have "comp_nf (comp_nf P' (Extn Q' x W')) V'
      = comp_nf P' (Extn (comp_nf Q' V') x (comp_nf W' V'))"
    by (simp add: comp_nf_assoc)
  moreover have "App (comp_nf (Lam x P) (comp_nf W V)) (comp_nf Q V)
      \<Rrightarrow>\<^sub>p\<^sub>a\<^sub>r comp_nf P' (Extn (comp_nf Q' V') x (comp_nf W' V'))"
    using ParBeta2.hyps(2) ParBeta2.IH(2)[OF ParBeta2.prems] ParBeta2.IH(3)[OF ParBeta2.prems]
    by (rule par_beta_nf)
  ultimately show ?case by (simp only:)
qed

text \<open>Lemma 3.11 as stated in the paper.\<close>

theorem par_snf_Comp:
  assumes "U \<Rrightarrow>\<^sub>p\<^sub>a\<^sub>r U'" "V \<Rrightarrow>\<^sub>p\<^sub>a\<^sub>r V'"
  shows "snf (Comp U V) \<Rrightarrow>\<^sub>p\<^sub>a\<^sub>r snf (Comp U' V')"
proof -
  have "snf (Comp U V) = comp_nf U V"
    using par_NF1[OF assms(1)] par_NF1[OF assms(2)] by (rule snf_Comp_NF)
  moreover have "snf (Comp U' V') = comp_nf U' V'"
    using par_NF2[OF assms(1)] par_NF2[OF assms(2)] by (rule snf_Comp_NF)
  moreover have "comp_nf U V \<Rrightarrow>\<^sub>p\<^sub>a\<^sub>r comp_nf U' V'"
    using assms by (rule par_comp_nf)
  ultimately show ?thesis by (simp only:)
qed

lemmas Lemma_3_11 = par_snf_Comp

lemma par_beta_snf:
  assumes "P \<Rrightarrow>\<^sub>p\<^sub>a\<^sub>r P'" "Q \<Rrightarrow>\<^sub>p\<^sub>a\<^sub>r Q'" "W \<Rrightarrow>\<^sub>p\<^sub>a\<^sub>r W'"
  shows "App (snf (Comp (Lam x P) W)) Q \<Rrightarrow>\<^sub>p\<^sub>a\<^sub>r snf (Comp P' (Extn Q' x W'))"
proof -
  have "snf (Comp (Lam x P) W) = comp_nf (Lam x P) W"
    using par_NF1[OF assms(1)] par_NF1[OF assms(3)] by (rule snf_Comp_Lam)
  moreover have "snf (Comp P' (Extn Q' x W')) = comp_nf P' (Extn Q' x W')"
    using par_NF2[OF assms(1)] par_NF2[OF assms(2)] par_NF2[OF assms(3)]
    by (rule snf_Comp_Extn)
  moreover have "App (comp_nf (Lam x P) W) Q \<Rrightarrow>\<^sub>p\<^sub>a\<^sub>r comp_nf P' (Extn Q' x W')"
    using assms by (rule par_beta_nf)
  ultimately show ?thesis by (simp only:)
qed

subsection \<open>The claim in the proof of Lemma 3.6\<close>

text \<open>If \<open>M \<longrightarrow>\<^sub>\<beta> N\<close>, then \<open>\<sigma>(M) \<Rrightarrow>\<^sub>p\<^sub>a\<^sub>r \<sigma>(N)\<close>.  By induction on \<open>M \<longrightarrow>\<^sub>\<beta> N\<close>, using
  Lemmas 3.10 and 3.11 only.\<close>

theorem bet_par_snf: "M \<rightarrow>\<^sub>\<beta> N \<Longrightarrow> snf M \<Rrightarrow>\<^sub>p\<^sub>a\<^sub>r snf N"
proof (induction rule: bet.induct)
  case (Beta1 x M L N)
  have "snf (App (Comp (Lam x M) L) N) = App (snf (Comp (Lam x (snf M)) (snf L))) (snf N)"
    by (simp add: snf_Comp)
  moreover have "snf (Comp M (Extn N x L)) = snf (Comp (snf M) (Extn (snf N) x (snf L)))"
    by (simp add: snf_Comp)
  moreover have "App (snf (Comp (Lam x (snf M)) (snf L))) (snf N)
      \<Rrightarrow>\<^sub>p\<^sub>a\<^sub>r snf (Comp (snf M) (Extn (snf N) x (snf L)))"
    using par_refl[OF NF_snf] par_refl[OF NF_snf] par_refl[OF NF_snf] by (rule par_beta_snf)
  ultimately show ?case by (simp only:)
next
  case (Beta2 x M N)
  have "snf (App (Lam x M) N) = App (Lam x (snf M)) (snf N)"
    by simp
  moreover have "snf (Comp M (Extn N x Id)) = snf (Comp (snf M) (Extn (snf N) x Id))"
    by (simp add: snf_Comp)
  moreover have "App (Lam x (snf M)) (snf N) \<Rrightarrow>\<^sub>p\<^sub>a\<^sub>r snf (Comp (snf M) (Extn (snf N) x Id))"
    using par_refl[OF NF_snf] par_refl[OF NF_snf] by (rule par.ParBeta1)
  ultimately show ?case by (simp only:)
next
  case (AppL M N L)
  show ?case unfolding snf.simps by (rule par.ParApp[OF AppL.IH par_refl[OF NF_snf]])
next
  case (AppR M N L)
  show ?case unfolding snf.simps by (rule par.ParApp[OF par_refl[OF NF_snf] AppR.IH])
next
  case (Lam M N x)
  show ?case unfolding snf.simps by (rule par.ParLam[OF Lam.IH])
next
  case (CompL M N L)
  show ?case unfolding snf.simps by (rule par_comp_nf[OF CompL.IH par_refl[OF NF_snf]])
next
  case (CompR M N L)
  show ?case unfolding snf.simps by (rule par_comp_nf[OF par_refl[OF NF_snf] CompR.IH])
next
  case (ExtnL M N x L)
  show ?case unfolding snf.simps by (rule par.ParExtn[OF ExtnL.IH par_refl[OF NF_snf]])
next
  case (ExtnR M N L x)
  show ?case unfolding snf.simps by (rule par.ParExtn[OF par_refl[OF NF_snf] ExtnR.IH])
qed

lemmas Lemma_3_6_claim = bet_par_snf

subsection \<open>Definition 3.12 and Lemma 3.13\<close>

text \<open>
  The transformation \<open>U\<^sup>*\<close>.  Isabelle requires a total function; the clauses are tried in
  order, which realizes the side condition of the fourth clause of the paper.  The last
  clause only concerns terms that are not \<open>\<sigma>\<close>-normal, and its value is never used.
\<close>

fun star :: "trm \<Rightarrow> trm" where
  "star Id = Id"
| "star (Extn U1 x U2) = Extn (star U1) x (star U2)"
| "star (Var x) = Var x"
| "star (App (Lam x U1) U2) = snf (Comp (star U1) (Extn (star U2) x Id))"
| "star (App (Comp (Lam x U1) U2) U3) = snf (Comp (star U1) (Extn (star U3) x (star U2)))"
| "star (App U1 U2) = App (star U1) (star U2)"
| "star (Lam x U) = Lam x (star U)"
| "star (Comp (Lam x U) V) = snf (Comp (Lam x (star U)) (star V))"
| "star (Comp (Var x) W) = snf (Comp (Var x) (star W))"
| "star (Comp U V) = Comp (star U) (star V)"

lemmas Definition_3_12 = star.simps

lemma star_App_other:
  assumes "\<forall>x P. U1 \<noteq> Lam x P" "\<forall>x P W. U1 \<noteq> Comp (Lam x P) W"
  shows "star (App U1 U2) = App (star U1) (star U2)"
proof (cases U1)
  case (Comp A B)
  with assms(2) show ?thesis by (cases A) auto
qed (use assms in auto)

text \<open>
  Lemma 3.13 (the triangle property).  The paper uses structural induction on the derivation
  of \<open>U \<Rrightarrow>\<^sub>p\<^sub>a\<^sub>r V\<close>; in the case ParApp it also uses the induction hypothesis for the
  premises of the derivation of the left subterm.  We therefore use induction on the size of
  \<open>U\<close> and analyse the last rule of the derivation.
\<close>

theorem par_star: "U \<Rrightarrow>\<^sub>p\<^sub>a\<^sub>r V \<Longrightarrow> V \<Rrightarrow>\<^sub>p\<^sub>a\<^sub>r star U"
proof (induction U arbitrary: V rule: measure_induct_rule[where f = "size :: trm \<Rightarrow> nat"])
  case (less U)
  from less.prems show ?case
  proof cases
    case (ParVar x)
    then show ?thesis by (simp add: par.ParVar)
  next
    case (ParLam U1 U1' x)
    have "size U1 < size U" using ParLam(1) by simp
    then have "U1' \<Rrightarrow>\<^sub>p\<^sub>a\<^sub>r star U1" using ParLam(3) by (rule less.IH)
    then show ?thesis using ParLam(1,2) by (simp add: par.ParLam)
  next
    case (ParApp U1 U1' U2 U2')
    have "size U2 < size U" using ParApp(1) by simp
    then have IH2: "U2' \<Rrightarrow>\<^sub>p\<^sub>a\<^sub>r star U2" using ParApp(4) by (rule less.IH)
    consider (lam) x P where "U1 = Lam x P"
      | (clam) x P W where "U1 = Comp (Lam x P) W"
      | (other) "\<forall>x P. U1 \<noteq> Lam x P" "\<forall>x P W. U1 \<noteq> Comp (Lam x P) W"
      by blast
    then show ?thesis
    proof cases
      case (lam x P)
      from ParApp(3) obtain P' where U1': "U1' = Lam x P'" and PP': "P \<Rrightarrow>\<^sub>p\<^sub>a\<^sub>r P'"
        unfolding lam by blast
      have "size P < size U" using ParApp(1) lam by simp
      then have "P' \<Rrightarrow>\<^sub>p\<^sub>a\<^sub>r star P" using PP' by (rule less.IH)
      then have "App (Lam x P') U2' \<Rrightarrow>\<^sub>p\<^sub>a\<^sub>r snf (Comp (star P) (Extn (star U2) x Id))"
        using IH2 by (rule par.ParBeta1)
      then show ?thesis using ParApp(1,2) lam U1' by simp
    next
      case (clam x P W)
      from ParApp(3) obtain P' W' where U1': "U1' = snf (Comp (Lam x P') W')"
        and PP': "P \<Rrightarrow>\<^sub>p\<^sub>a\<^sub>r P'" and WW': "W \<Rrightarrow>\<^sub>p\<^sub>a\<^sub>r W'"
        unfolding clam by (blast elim: par_CompLamE)
      have "size P < size U" using ParApp(1) clam by simp
      then have IHP: "P' \<Rrightarrow>\<^sub>p\<^sub>a\<^sub>r star P" using PP' by (rule less.IH)
      have "size W < size U" using ParApp(1) clam by simp
      then have IHW: "W' \<Rrightarrow>\<^sub>p\<^sub>a\<^sub>r star W" using WW' by (rule less.IH)
      have "App (snf (Comp (Lam x P') W')) U2'
          \<Rrightarrow>\<^sub>p\<^sub>a\<^sub>r snf (Comp (star P) (Extn (star U2) x (star W)))"
        using IHP IH2 IHW by (rule par_beta_snf)
      then show ?thesis using ParApp(1,2) clam U1' by simp
    next
      case other
      then have eq: "star (App U1 U2) = App (star U1) (star U2)" by (rule star_App_other)
      have "size U1 < size U" using ParApp(1) by simp
      then have "U1' \<Rrightarrow>\<^sub>p\<^sub>a\<^sub>r star U1" using ParApp(3) by (rule less.IH)
      then have "App U1' U2' \<Rrightarrow>\<^sub>p\<^sub>a\<^sub>r App (star U1) (star U2)" using IH2 by (rule par.ParApp)
      then show ?thesis using ParApp(1,2) eq by simp
    qed
  next
    case ParId
    then show ?thesis by (simp add: par.ParId)
  next
    case (ParExtn U1 U1' U2 U2' x)
    have "size U1 < size U" using ParExtn(1) by simp
    then have "U1' \<Rrightarrow>\<^sub>p\<^sub>a\<^sub>r star U1" using ParExtn(3) by (rule less.IH)
    moreover have "size U2 < size U" using ParExtn(1) by simp
    then have "U2' \<Rrightarrow>\<^sub>p\<^sub>a\<^sub>r star U2" using ParExtn(4) by (rule less.IH)
    ultimately show ?thesis using ParExtn(1,2) by (simp add: par.ParExtn)
  next
    case (ParLamComp P P' W W' x)
    have "size P < size U" using ParLamComp(1) by simp
    then have IHP: "P' \<Rrightarrow>\<^sub>p\<^sub>a\<^sub>r star P" using ParLamComp(3) by (rule less.IH)
    have "size W < size U" using ParLamComp(1) by simp
    then have IHW: "W' \<Rrightarrow>\<^sub>p\<^sub>a\<^sub>r star W" using ParLamComp(4) by (rule less.IH)
    have "snf (Comp (Lam x P') W') \<Rrightarrow>\<^sub>p\<^sub>a\<^sub>r snf (Comp (Lam x (star P)) (star W))"
      by (rule par_snf_Comp[OF par.ParLam[OF IHP] IHW])
    then show ?thesis using ParLamComp(1,2) by simp
  next
    case (ParVarComp W W' x)
    have "size W < size U" using ParVarComp(1) by simp
    then have IHW: "W' \<Rrightarrow>\<^sub>p\<^sub>a\<^sub>r star W" using ParVarComp(3) by (rule less.IH)
    have "snf (Comp (Var x) W') \<Rrightarrow>\<^sub>p\<^sub>a\<^sub>r snf (Comp (Var x) (star W))"
      by (rule par_snf_Comp[OF par.ParVar IHW])
    then show ?thesis using ParVarComp(1,2) by simp
  next
    case (ParBeta1 P P' Q Q' x)
    have "size P < size U" using ParBeta1(1) by simp
    then have IHP: "P' \<Rrightarrow>\<^sub>p\<^sub>a\<^sub>r star P" using ParBeta1(3) by (rule less.IH)
    have "size Q < size U" using ParBeta1(1) by simp
    then have IHQ: "Q' \<Rrightarrow>\<^sub>p\<^sub>a\<^sub>r star Q" using ParBeta1(4) by (rule less.IH)
    have "snf (Comp P' (Extn Q' x Id)) \<Rrightarrow>\<^sub>p\<^sub>a\<^sub>r snf (Comp (star P) (Extn (star Q) x Id))"
      by (rule par_snf_Comp[OF IHP par.ParExtn[OF IHQ par.ParId]])
    then show ?thesis using ParBeta1(1,2) by simp
  next
    case (ParBeta2 W P P' Q Q' W' x)
    have "size P < size U" using ParBeta2(1) by simp
    then have IHP: "P' \<Rrightarrow>\<^sub>p\<^sub>a\<^sub>r star P" using ParBeta2(4) by (rule less.IH)
    have "size Q < size U" using ParBeta2(1) by simp
    then have IHQ: "Q' \<Rrightarrow>\<^sub>p\<^sub>a\<^sub>r star Q" using ParBeta2(5) by (rule less.IH)
    have "size W < size U" using ParBeta2(1) by simp
    then have IHW: "W' \<Rrightarrow>\<^sub>p\<^sub>a\<^sub>r star W" using ParBeta2(6) by (rule less.IH)
    have "snf (Comp P' (Extn Q' x W')) \<Rrightarrow>\<^sub>p\<^sub>a\<^sub>r snf (Comp (star P) (Extn (star Q) x (star W)))"
      by (rule par_snf_Comp[OF IHP par.ParExtn[OF IHQ IHW]])
    then show ?thesis using ParBeta2(1,2) by simp
  qed
qed

theorem par_diamond: "diamond par"
  unfolding diamond_def using par_star by blast

lemmas Lemma_3_13 = par_star par_diamond

text \<open>As stated in Definition 3.12, \<open>U\<^sup>*\<close> is \<open>\<sigma>\<close>-normal if \<open>U\<close> is.\<close>

corollary NF_star: "NF U \<Longrightarrow> NF (star U)"
  by (rule par_NF2[OF par_star[OF par_refl]])

subsection \<open>Lemma 3.14\<close>

text \<open>First inclusion: \<open>\<longrightarrow>\<^sub>\<beta>\<^sub>/\<^sub>\<sigma> \<subseteq> \<Rrightarrow>\<^sub>p\<^sub>a\<^sub>r\<close>, by the claim in the proof of Lemma 3.6.\<close>

theorem bs_imp_par: "U \<rightarrow>\<^sub>\<beta>\<^sub>\<sigma> V \<Longrightarrow> U \<Rrightarrow>\<^sub>p\<^sub>a\<^sub>r V"
proof -
  assume "U \<rightarrow>\<^sub>\<beta>\<^sub>\<sigma> V"
  then obtain N where "NF U" "U \<rightarrow>\<^sub>\<beta> N" "V = snf N" by (rule beta_sigmaE)
  have "snf U = U" using \<open>NF U\<close> by (rule snf_NF)
  moreover have "snf U \<Rrightarrow>\<^sub>p\<^sub>a\<^sub>r snf N" using \<open>U \<rightarrow>\<^sub>\<beta> N\<close> by (rule bet_par_snf)
  ultimately show "U \<Rrightarrow>\<^sub>p\<^sub>a\<^sub>r V" using \<open>V = snf N\<close> by (simp only:)
qed

text \<open>(C4): \<open>\<longrightarrow>\<^sub>\<beta>\<^sub>/\<^sub>\<sigma>\<close> is compatible with application, abstraction and extension.\<close>

lemma bs_AppL:
  assumes "U \<rightarrow>\<^sub>\<beta>\<^sub>\<sigma> U'" "NF V"
  shows "App U V \<rightarrow>\<^sub>\<beta>\<^sub>\<sigma> App U' V"
proof -
  obtain N where "NF U" "U \<rightarrow>\<^sub>\<beta> N" "U' = snf N" using assms(1) by (rule beta_sigmaE)
  show ?thesis
  proof (rule beta_sigmaI[where N = "App N V"])
    show "NF (App U V)" using \<open>NF U\<close> assms(2) by (rule NF.NF_App)
    show "App U V \<rightarrow>\<^sub>\<beta> App N V" using \<open>U \<rightarrow>\<^sub>\<beta> N\<close> by (rule bet.AppL)
    show "App U' V = snf (App N V)" using \<open>U' = snf N\<close> assms(2) by (simp add: snf_NF)
  qed
qed

lemma bs_AppR:
  assumes "V \<rightarrow>\<^sub>\<beta>\<^sub>\<sigma> V'" "NF U"
  shows "App U V \<rightarrow>\<^sub>\<beta>\<^sub>\<sigma> App U V'"
proof -
  obtain N where "NF V" "V \<rightarrow>\<^sub>\<beta> N" "V' = snf N" using assms(1) by (rule beta_sigmaE)
  show ?thesis
  proof (rule beta_sigmaI[where N = "App U N"])
    show "NF (App U V)" using assms(2) \<open>NF V\<close> by (rule NF.NF_App)
    show "App U V \<rightarrow>\<^sub>\<beta> App U N" using \<open>V \<rightarrow>\<^sub>\<beta> N\<close> by (rule bet.AppR)
    show "App U V' = snf (App U N)" using \<open>V' = snf N\<close> assms(2) by (simp add: snf_NF)
  qed
qed

lemma bs_Lam:
  assumes "U \<rightarrow>\<^sub>\<beta>\<^sub>\<sigma> U'"
  shows "Lam x U \<rightarrow>\<^sub>\<beta>\<^sub>\<sigma> Lam x U'"
proof -
  obtain N where "NF U" "U \<rightarrow>\<^sub>\<beta> N" "U' = snf N" using assms by (rule beta_sigmaE)
  show ?thesis
  proof (rule beta_sigmaI[where N = "Lam x N"])
    show "NF (Lam x U)" using \<open>NF U\<close> by (rule NF.NF_Lam)
    show "Lam x U \<rightarrow>\<^sub>\<beta> Lam x N" using \<open>U \<rightarrow>\<^sub>\<beta> N\<close> by (rule bet.Lam)
    show "Lam x U' = snf (Lam x N)" using \<open>U' = snf N\<close> by simp
  qed
qed

lemma bs_ExtnL:
  assumes "U \<rightarrow>\<^sub>\<beta>\<^sub>\<sigma> U'" "NF V"
  shows "Extn U x V \<rightarrow>\<^sub>\<beta>\<^sub>\<sigma> Extn U' x V"
proof -
  obtain N where "NF U" "U \<rightarrow>\<^sub>\<beta> N" "U' = snf N" using assms(1) by (rule beta_sigmaE)
  show ?thesis
  proof (rule beta_sigmaI[where N = "Extn N x V"])
    show "NF (Extn U x V)" using \<open>NF U\<close> assms(2) by (rule NF.NF_Extn)
    show "Extn U x V \<rightarrow>\<^sub>\<beta> Extn N x V" using \<open>U \<rightarrow>\<^sub>\<beta> N\<close> by (rule bet.ExtnL)
    show "Extn U' x V = snf (Extn N x V)" using \<open>U' = snf N\<close> assms(2) by (simp add: snf_NF)
  qed
qed

lemma bs_ExtnR:
  assumes "V \<rightarrow>\<^sub>\<beta>\<^sub>\<sigma> V'" "NF U"
  shows "Extn U x V \<rightarrow>\<^sub>\<beta>\<^sub>\<sigma> Extn U x V'"
proof -
  obtain N where "NF V" "V \<rightarrow>\<^sub>\<beta> N" "V' = snf N" using assms(1) by (rule beta_sigmaE)
  show ?thesis
  proof (rule beta_sigmaI[where N = "Extn U x N"])
    show "NF (Extn U x V)" using assms(2) \<open>NF V\<close> by (rule NF.NF_Extn)
    show "Extn U x V \<rightarrow>\<^sub>\<beta> Extn U x N" using \<open>V \<rightarrow>\<^sub>\<beta> N\<close> by (rule bet.ExtnR)
    show "Extn U x V' = snf (Extn U x N)" using \<open>V' = snf N\<close> assms(2) by (simp add: snf_NF)
  qed
qed

lemmas Lemma_3_14_C4 = bs_AppL bs_AppR bs_Lam bs_ExtnL bs_ExtnR

lemma bs_steps_App:
  assumes "U \<rightarrow>\<^sub>\<beta>\<^sub>\<sigma>\<^sup>* U'" "V \<rightarrow>\<^sub>\<beta>\<^sub>\<sigma>\<^sup>* V'" "NF U" "NF V"
  shows "App U V \<rightarrow>\<^sub>\<beta>\<^sub>\<sigma>\<^sup>* App U' V'"
proof -
  have "App U V \<rightarrow>\<^sub>\<beta>\<^sub>\<sigma>\<^sup>* App U' V"
    using assms(1) by (rule steps_map1[where f = "\<lambda>U. App U V"]) (erule bs_AppL[OF _ assms(4)])
  moreover have "App U' V \<rightarrow>\<^sub>\<beta>\<^sub>\<sigma>\<^sup>* App U' V'"
    using assms(2) by (rule steps_map1[where f = "\<lambda>V. App U' V"])
      (erule bs_AppR[OF _ beta_sigma_steps_NF[OF assms(1,3)]])
  ultimately show ?thesis by (rule rtranclp_trans)
qed

lemma bs_steps_Lam:
  assumes "U \<rightarrow>\<^sub>\<beta>\<^sub>\<sigma>\<^sup>* U'"
  shows "Lam x U \<rightarrow>\<^sub>\<beta>\<^sub>\<sigma>\<^sup>* Lam x U'"
  using assms by (rule steps_map1[where f = "Lam x"]) (erule bs_Lam)

lemma bs_steps_Extn:
  assumes "U \<rightarrow>\<^sub>\<beta>\<^sub>\<sigma>\<^sup>* U'" "V \<rightarrow>\<^sub>\<beta>\<^sub>\<sigma>\<^sup>* V'" "NF U" "NF V"
  shows "Extn U x V \<rightarrow>\<^sub>\<beta>\<^sub>\<sigma>\<^sup>* Extn U' x V'"
proof -
  have "Extn U x V \<rightarrow>\<^sub>\<beta>\<^sub>\<sigma>\<^sup>* Extn U' x V"
    using assms(1) by (rule steps_map1[where f = "\<lambda>U. Extn U x V"])
      (erule bs_ExtnL[OF _ assms(4)])
  moreover have "Extn U' x V \<rightarrow>\<^sub>\<beta>\<^sub>\<sigma>\<^sup>* Extn U' x V'"
    using assms(2) by (rule steps_map1[where f = "\<lambda>V. Extn U' x V"])
      (erule bs_ExtnR[OF _ beta_sigma_steps_NF[OF assms(1,3)]])
  ultimately show ?thesis by (rule rtranclp_trans)
qed

text \<open>(C1), with \<open>\<sigma>(x\<circ>U)\<close> written as \<open>var_nf x U\<close>; by induction on \<open>U\<close>, as in the paper.\<close>

lemma bs_var_nf_other:
  assumes "NF U" "U \<rightarrow>\<^sub>\<beta> N" "U \<noteq> Id" "\<not> is_extn U"
  shows "var_nf x U \<rightarrow>\<^sub>\<beta>\<^sub>\<sigma> var_nf x (snf N)"
proof -
  have "var_nf x U = Comp (Var x) U" using assms(3,4) by (rule var_nf_other)
  moreover have "Comp (Var x) U \<rightarrow>\<^sub>\<beta>\<^sub>\<sigma> var_nf x (snf N)"
  proof (rule beta_sigmaI[where N = "Comp (Var x) N"])
    show "NF (Comp (Var x) U)" using assms(1,3,4) by (rule NF.NF_VarComp)
    show "Comp (Var x) U \<rightarrow>\<^sub>\<beta> Comp (Var x) N" using assms(2) by (rule bet.CompR)
    show "var_nf x (snf N) = snf (Comp (Var x) N)" by (simp add: snf_Comp)
  qed
  ultimately show ?thesis by (simp only:)
qed

lemma bs_var_nf: "NF U \<Longrightarrow> U \<rightarrow>\<^sub>\<beta> N \<Longrightarrow> var_nf x U \<rightarrow>\<^sub>\<beta>\<^sub>\<sigma>\<^sup>* var_nf x (snf N)"
proof (induction U arbitrary: N)
  case (Var y)
  have "var_nf x (Var y) \<rightarrow>\<^sub>\<beta>\<^sub>\<sigma> var_nf x (snf N)"
    using Var.prems by (rule bs_var_nf_other) simp_all
  then show ?case by (rule r_into_rtranclp)
next
  case (Lam y U)
  have "var_nf x (Lam y U) \<rightarrow>\<^sub>\<beta>\<^sub>\<sigma> var_nf x (snf N)"
    using Lam.prems by (rule bs_var_nf_other) simp_all
  then show ?case by (rule r_into_rtranclp)
next
  case (App U1 U2)
  have "var_nf x (App U1 U2) \<rightarrow>\<^sub>\<beta>\<^sub>\<sigma> var_nf x (snf N)"
    using App.prems by (rule bs_var_nf_other) simp_all
  then show ?case by (rule r_into_rtranclp)
next
  case Id
  then show ?case by blast
next
  case (Extn U1 y U2)
  have NF1: "NF U1" and NF2: "NF U2" using Extn.prems(1) by auto
  from Extn.prems(2) show ?case
  proof (rule bet_ExtnE)
    fix N1 assume N: "N = Extn N1 y U2" and st: "U1 \<rightarrow>\<^sub>\<beta> N1"
    show ?thesis
    proof (cases "x = y")
      case True
      have "U1 \<rightarrow>\<^sub>\<beta>\<^sub>\<sigma> snf N1" using NF1 st refl by (rule beta_sigmaI)
      then show ?thesis using True N by simp
    next
      case False
      then show ?thesis using N NF2 by (simp add: snf_NF)
    qed
  next
    fix N2 assume N: "N = Extn U1 y N2" and st: "U2 \<rightarrow>\<^sub>\<beta> N2"
    show ?thesis
    proof (cases "x = y")
      case True
      then show ?thesis using N NF1 by (simp add: snf_NF)
    next
      case False
      have "var_nf x U2 \<rightarrow>\<^sub>\<beta>\<^sub>\<sigma>\<^sup>* var_nf x (snf N2)" using NF2 st by (rule Extn.IH(2))
      then show ?thesis using False N by simp
    qed
  qed
next
  case (Comp U1 U2)
  have "var_nf x (Comp U1 U2) \<rightarrow>\<^sub>\<beta>\<^sub>\<sigma> var_nf x (snf N)"
    using Comp.prems by (rule bs_var_nf_other) simp_all
  then show ?case by (rule r_into_rtranclp)
qed

lemma bs_steps_var_nf:
  assumes "U \<rightarrow>\<^sub>\<beta>\<^sub>\<sigma>\<^sup>* U'"
  shows "var_nf x U \<rightarrow>\<^sub>\<beta>\<^sub>\<sigma>\<^sup>* var_nf x U'"
  using assms
proof (rule steps_map[where f = "var_nf x"])
  fix a b assume "a \<rightarrow>\<^sub>\<beta>\<^sub>\<sigma> b"
  then obtain N where "NF a" "a \<rightarrow>\<^sub>\<beta> N" "b = snf N" by (rule beta_sigmaE)
  then show "var_nf x a \<rightarrow>\<^sub>\<beta>\<^sub>\<sigma>\<^sup>* var_nf x b" by (simp add: bs_var_nf)
qed

text \<open>(C2), with \<open>\<sigma>((\<lambda>y.P)\<circ>U)\<close> written as \<open>comp_nf (Lam y P) U\<close>.\<close>

lemma bs_comp_nf_Lam_R:
  assumes "U \<rightarrow>\<^sub>\<beta>\<^sub>\<sigma> U'" "NF P"
  shows "comp_nf (Lam y P) U \<rightarrow>\<^sub>\<beta>\<^sub>\<sigma> comp_nf (Lam y P) U'"
proof -
  obtain N where "NF U" "U \<rightarrow>\<^sub>\<beta> N" "U' = snf N" using assms(1) by (rule beta_sigmaE)
  have "U \<noteq> Id" using \<open>U \<rightarrow>\<^sub>\<beta> N\<close> by auto
  then have "comp_nf (Lam y P) U = Comp (Lam y P) U" by simp
  moreover have "Comp (Lam y P) U \<rightarrow>\<^sub>\<beta>\<^sub>\<sigma> comp_nf (Lam y P) U'"
  proof (rule beta_sigmaI[where N = "Comp (Lam y P) N"])
    show "NF (Comp (Lam y P) U)" using assms(2) \<open>NF U\<close> \<open>U \<noteq> Id\<close> by (rule NF.NF_LamComp)
    show "Comp (Lam y P) U \<rightarrow>\<^sub>\<beta> Comp (Lam y P) N" using \<open>U \<rightarrow>\<^sub>\<beta> N\<close> by (rule bet.CompR)
    show "comp_nf (Lam y P) U' = snf (Comp (Lam y P) N)"
      using \<open>U' = snf N\<close> assms(2) by (simp add: snf_Comp snf_NF)
  qed
  ultimately show ?thesis by (simp only:)
qed

lemma bs_steps_comp_nf_Lam_R:
  assumes "U \<rightarrow>\<^sub>\<beta>\<^sub>\<sigma>\<^sup>* U'" "NF P"
  shows "comp_nf (Lam y P) U \<rightarrow>\<^sub>\<beta>\<^sub>\<sigma>\<^sup>* comp_nf (Lam y P) U'"
  using assms(1) by (rule steps_map1[where f = "comp_nf (Lam y P)"])
    (erule bs_comp_nf_Lam_R[OF _ assms(2)])

text \<open>(C3), with \<open>\<sigma>((\<lambda>y.P)\<circ>U)\<close> written as \<open>comp_nf (Lam y P) U\<close>.\<close>

lemma bs_comp_nf_Lam_L:
  assumes "P \<rightarrow>\<^sub>\<beta>\<^sub>\<sigma> P'" "NF U"
  shows "comp_nf (Lam y P) U \<rightarrow>\<^sub>\<beta>\<^sub>\<sigma> comp_nf (Lam y P') U"
proof (cases "U = Id")
  case True
  then show ?thesis using bs_Lam[OF assms(1)] by simp
next
  case False
  obtain N where "NF P" "P \<rightarrow>\<^sub>\<beta> N" "P' = snf N" using assms(1) by (rule beta_sigmaE)
  have "comp_nf (Lam y P) U = Comp (Lam y P) U" using False by simp
  moreover have "Comp (Lam y P) U \<rightarrow>\<^sub>\<beta>\<^sub>\<sigma> comp_nf (Lam y P') U"
  proof (rule beta_sigmaI[where N = "Comp (Lam y N) U"])
    show "NF (Comp (Lam y P) U)" using \<open>NF P\<close> assms(2) False by (rule NF.NF_LamComp)
    show "Comp (Lam y P) U \<rightarrow>\<^sub>\<beta> Comp (Lam y N) U"
      by (rule bet.CompL[OF bet.Lam[OF \<open>P \<rightarrow>\<^sub>\<beta> N\<close>]])
    show "comp_nf (Lam y P') U = snf (Comp (Lam y N) U)"
      using \<open>P' = snf N\<close> assms(2) by (simp add: snf_Comp snf_NF)
  qed
  ultimately show ?thesis by (simp only:)
qed

lemma bs_steps_comp_nf_Lam_L:
  assumes "P \<rightarrow>\<^sub>\<beta>\<^sub>\<sigma>\<^sup>* P'" "NF U"
  shows "comp_nf (Lam y P) U \<rightarrow>\<^sub>\<beta>\<^sub>\<sigma>\<^sup>* comp_nf (Lam y P') U"
  using assms(1) by (rule steps_map1[where f = "\<lambda>P. comp_nf (Lam y P) U"])
    (erule bs_comp_nf_Lam_L[OF _ assms(2)])

text \<open>(C1)--(C3) as stated in the paper.\<close>

lemma bs_C1:
  assumes "U \<rightarrow>\<^sub>\<beta>\<^sub>\<sigma> U'"
  shows "snf (Comp (Var x) U) \<rightarrow>\<^sub>\<beta>\<^sub>\<sigma>\<^sup>* snf (Comp (Var x) U')"
proof -
  have "NF U" "NF U'" using beta_sigma_NF[OF assms] by auto
  then have "snf (Comp (Var x) U) = var_nf x U" "snf (Comp (Var x) U') = var_nf x U'"
    by (simp_all add: snf_Comp_Var)
  moreover have "var_nf x U \<rightarrow>\<^sub>\<beta>\<^sub>\<sigma>\<^sup>* var_nf x U'"
    using r_into_rtranclp[of beta_sigma, OF assms] by (rule bs_steps_var_nf)
  ultimately show ?thesis by (simp only:)
qed

lemma bs_C2:
  assumes "U \<rightarrow>\<^sub>\<beta>\<^sub>\<sigma> U'" "NF P"
  shows "snf (Comp (Lam y P) U) \<rightarrow>\<^sub>\<beta>\<^sub>\<sigma>\<^sup>* snf (Comp (Lam y P) U')"
proof -
  have "NF U" "NF U'" using beta_sigma_NF[OF assms(1)] by auto
  then have "snf (Comp (Lam y P) U) = comp_nf (Lam y P) U"
    "snf (Comp (Lam y P) U') = comp_nf (Lam y P) U'"
    using assms(2) by (simp_all add: snf_Comp_Lam)
  moreover have "comp_nf (Lam y P) U \<rightarrow>\<^sub>\<beta>\<^sub>\<sigma> comp_nf (Lam y P) U'"
    using assms by (rule bs_comp_nf_Lam_R)
  ultimately show ?thesis by (simp only: r_into_rtranclp)
qed

lemma bs_C3:
  assumes "P \<rightarrow>\<^sub>\<beta>\<^sub>\<sigma> P'" "NF U"
  shows "snf (Comp (Lam y P) U) \<rightarrow>\<^sub>\<beta>\<^sub>\<sigma> snf (Comp (Lam y P') U)"
proof -
  have "NF P" "NF P'" using beta_sigma_NF[OF assms(1)] by auto
  then have "snf (Comp (Lam y P) U) = comp_nf (Lam y P) U"
    "snf (Comp (Lam y P') U) = comp_nf (Lam y P') U"
    using assms(2) by (simp_all add: snf_Comp_Lam)
  moreover have "comp_nf (Lam y P) U \<rightarrow>\<^sub>\<beta>\<^sub>\<sigma> comp_nf (Lam y P') U"
    using assms by (rule bs_comp_nf_Lam_L)
  ultimately show ?thesis by (simp only:)
qed

lemmas Lemma_3_14_C1 = bs_C1
lemmas Lemma_3_14_C2 = bs_C2
lemmas Lemma_3_14_C3 = bs_C3

text \<open>The last step of the cases ParBeta1 and ParBeta2.\<close>

lemma bs_beta_nf:
  assumes "NF P" "NF Q" "NF W"
  shows "App (comp_nf (Lam x P) W) Q \<rightarrow>\<^sub>\<beta>\<^sub>\<sigma> comp_nf P (Extn Q x W)"
proof (cases "W = Id")
  case True
  show ?thesis
  proof (rule beta_sigmaI[where N = "Comp P (Extn Q x Id)"])
    show "NF (App (comp_nf (Lam x P) W) Q)"
      using True assms(1,2) by (simp add: NF.NF_App NF.NF_Lam)
    show "App (comp_nf (Lam x P) W) Q \<rightarrow>\<^sub>\<beta> Comp P (Extn Q x Id)"
      using True by (simp add: bet.Beta2)
    show "comp_nf P (Extn Q x W) = snf (Comp P (Extn Q x Id))"
      using True assms by (simp add: snf_Comp_Extn NF.NF_Id)
  qed
next
  case False
  show ?thesis
  proof (rule beta_sigmaI[where N = "Comp P (Extn Q x W)"])
    show "NF (App (comp_nf (Lam x P) W) Q)"
      using False assms by (simp add: NF.NF_App NF.NF_LamComp)
    show "App (comp_nf (Lam x P) W) Q \<rightarrow>\<^sub>\<beta> Comp P (Extn Q x W)"
      using False by (simp add: bet.Beta1)
    show "comp_nf P (Extn Q x W) = snf (Comp P (Extn Q x W))"
      using assms by (simp add: snf_Comp_Extn)
  qed
qed

text \<open>Second inclusion: \<open>\<Rrightarrow>\<^sub>p\<^sub>a\<^sub>r \<subseteq> \<longrightarrow>\<^sub>\<beta>\<^sub>/\<^sub>\<sigma>\<^sup>*\<close>, by induction on the derivation.
  It does not use Lemma 3.6.\<close>

theorem par_imp_bs_steps: "U \<Rrightarrow>\<^sub>p\<^sub>a\<^sub>r V \<Longrightarrow> U \<rightarrow>\<^sub>\<beta>\<^sub>\<sigma>\<^sup>* V"
proof (induction rule: par_induct_nf)
  case (ParVar x)
  show ?case by (rule rtranclp.rtrancl_refl)
next
  case (ParLam U U' x)
  show ?case using ParLam.IH by (rule bs_steps_Lam)
next
  case (ParApp U U' V V')
  show ?case
    using ParApp.IH(1) ParApp.IH(2) par_NF1[OF ParApp.hyps(1)] par_NF1[OF ParApp.hyps(2)]
    by (rule bs_steps_App)
next
  case ParId
  show ?case by (rule rtranclp.rtrancl_refl)
next
  case (ParExtn U U' V V' x)
  show ?case
    using ParExtn.IH(1) ParExtn.IH(2) par_NF1[OF ParExtn.hyps(1)] par_NF1[OF ParExtn.hyps(2)]
    by (rule bs_steps_Extn)
next
  case (ParLamComp U U' V V' x)
  have eq: "Comp (Lam x U) V = comp_nf (Lam x U) V" using ParLamComp.hyps(3) by simp
  have "comp_nf (Lam x U) V \<rightarrow>\<^sub>\<beta>\<^sub>\<sigma>\<^sup>* comp_nf (Lam x U') V"
    using ParLamComp.IH(1) par_NF1[OF ParLamComp.hyps(2)] by (rule bs_steps_comp_nf_Lam_L)
  moreover have "comp_nf (Lam x U') V \<rightarrow>\<^sub>\<beta>\<^sub>\<sigma>\<^sup>* comp_nf (Lam x U') V'"
    using ParLamComp.IH(2) par_NF2[OF ParLamComp.hyps(1)] by (rule bs_steps_comp_nf_Lam_R)
  ultimately show ?case unfolding eq by (rule rtranclp_trans)
next
  case (ParVarComp W W' x)
  have eq: "Comp (Var x) W = var_nf x W"
    using ParVarComp.hyps(2,3) by (simp add: var_nf_other)
  show ?case unfolding eq using ParVarComp.IH by (rule bs_steps_var_nf)
next
  case (ParBeta1 U U' V V' x)
  have "App (Lam x U) V \<rightarrow>\<^sub>\<beta>\<^sub>\<sigma>\<^sup>* App (Lam x U') V'"
    using bs_steps_Lam[OF ParBeta1.IH(1)] ParBeta1.IH(2)
      NF.NF_Lam[OF par_NF1[OF ParBeta1.hyps(1)]] par_NF1[OF ParBeta1.hyps(2)]
    by (rule bs_steps_App)
  moreover have "App (Lam x U') V' \<rightarrow>\<^sub>\<beta>\<^sub>\<sigma> comp_nf U' (Extn V' x Id)"
    using bs_beta_nf[OF par_NF2[OF ParBeta1.hyps(1)] par_NF2[OF ParBeta1.hyps(2)] NF.NF_Id]
    by simp
  ultimately show ?case by (rule rtranclp.rtrancl_into_rtrancl)
next
  case (ParBeta2 W U U' V V' W' x)
  have NFU: "NF U" and NFU': "NF U'" and NFV: "NF V" and NFV': "NF V'"
    and NFW: "NF W" and NFW': "NF W'"
    using par_NF[OF ParBeta2.hyps(2)] par_NF[OF ParBeta2.hyps(3)] par_NF[OF ParBeta2.hyps(4)]
    by auto
  have "comp_nf (Lam x U) W \<rightarrow>\<^sub>\<beta>\<^sub>\<sigma>\<^sup>* comp_nf (Lam x U') W"
    using ParBeta2.IH(1) NFW by (rule bs_steps_comp_nf_Lam_L)
  moreover have "comp_nf (Lam x U') W \<rightarrow>\<^sub>\<beta>\<^sub>\<sigma>\<^sup>* comp_nf (Lam x U') W'"
    using ParBeta2.IH(3) NFU' by (rule bs_steps_comp_nf_Lam_R)
  ultimately have "comp_nf (Lam x U) W \<rightarrow>\<^sub>\<beta>\<^sub>\<sigma>\<^sup>* comp_nf (Lam x U') W'"
    by (rule rtranclp_trans)
  then have "App (comp_nf (Lam x U) W) V \<rightarrow>\<^sub>\<beta>\<^sub>\<sigma>\<^sup>* App (comp_nf (Lam x U') W') V'"
    using ParBeta2.IH(2) NF_comp_nf[OF NF.NF_Lam[OF NFU] NFW] NFV by (rule bs_steps_App)
  moreover have "App (comp_nf (Lam x U') W') V' \<rightarrow>\<^sub>\<beta>\<^sub>\<sigma> comp_nf U' (Extn V' x W')"
    using NFU' NFV' NFW' by (rule bs_beta_nf)
  ultimately have "App (comp_nf (Lam x U) W) V \<rightarrow>\<^sub>\<beta>\<^sub>\<sigma>\<^sup>* comp_nf U' (Extn V' x W')"
    by (rule rtranclp.rtrancl_into_rtrancl)
  moreover have "App (Comp (Lam x U) W) V = App (comp_nf (Lam x U) W) V"
    using ParBeta2.hyps(1) by simp
  ultimately show ?case by (simp only:)
qed

lemmas Lemma_3_14 = bs_imp_par par_imp_bs_steps

subsection \<open>Lemmas 3.6 and 3.15\<close>

theorem bet_bs_steps:
  assumes "M \<rightarrow>\<^sub>\<beta> N"
  shows "snf M \<rightarrow>\<^sub>\<beta>\<^sub>\<sigma>\<^sup>* snf N"
  using par_imp_bs_steps[OF bet_par_snf[OF assms]] .

lemmas Lemma_3_6 = bet_bs_steps

theorem bs_CR: "CR beta_sigma"
  using par_diamond bs_imp_par par_imp_bs_steps by (rule CR_if_diamond_between)

lemmas Lemma_3_15 = bs_CR

subsection \<open>Theorem 3.16\<close>

lemma bs_normal: "U \<rightarrow>\<^sub>\<beta>\<^sub>\<sigma> V \<Longrightarrow> normal sig U \<and> normal sig V"
  unfolding beta_sigma_def by blast

lemma bs_imp_wr_steps: "U \<rightarrow>\<^sub>\<beta>\<^sub>\<sigma> V \<Longrightarrow> U \<rightarrow>\<^sub>w\<^sub>r\<^sup>* V"
proof -
  assume "U \<rightarrow>\<^sub>\<beta>\<^sub>\<sigma> V"
  then obtain N where "U \<rightarrow>\<^sub>\<beta> N" "N \<rightarrow>\<^sub>\<sigma>\<^sup>* V" unfolding beta_sigma_def by blast
  from bet_imp_wr[OF \<open>U \<rightarrow>\<^sub>\<beta> N\<close>] sig_steps_imp_wr_steps[OF \<open>N \<rightarrow>\<^sub>\<sigma>\<^sup>* V\<close>]
  show "U \<rightarrow>\<^sub>w\<^sub>r\<^sup>* V" by (rule converse_rtranclp_into_rtranclp)
qed

text \<open>Lemma 3.1 with \<open>R = \<longrightarrow>\<^sub>w\<^sub>r\<close>, \<open>R\<^sub>1 = \<longrightarrow>\<^sub>\<sigma>\<close>, \<open>R\<^sub>2 = \<longrightarrow>\<^sub>\<beta>\<close> and
  \<open>R' = \<longrightarrow>\<^sub>\<beta>\<^sub>/\<^sub>\<sigma>\<close>; \<open>\<longrightarrow>\<^sub>w\<^sub>r = \<longrightarrow>\<^sub>\<sigma> \<union> \<longrightarrow>\<^sub>\<beta>\<close> by Remark 2.5.1.\<close>

theorem wr_CR: "CR wr"
proof -
  have "CR beta_sigma \<longleftrightarrow> CR (\<lambda>a b. sig a b \<or> bet a b)"
  proof (rule interpretation_method)
    show "CR sig" by (rule sig_CR)
    show "SN sig" by (rule sig_SN)
    show "normal sig a \<and> normal sig b" if "a \<rightarrow>\<^sub>\<beta>\<^sub>\<sigma> b" for a b
      using that by (rule bs_normal)
    show "(\<lambda>a b. sig a b \<or> bet a b)\<^sup>*\<^sup>* a b" if "a \<rightarrow>\<^sub>\<beta>\<^sub>\<sigma> b" for a b
      using bs_imp_wr_steps[OF that] by (simp only: wr_eq_sup)
    show "beta_sigma\<^sup>*\<^sup>* (nf sig a) (nf sig b)" if "a \<rightarrow>\<^sub>\<beta> b" for a b
      unfolding nf_sig_eq_snf using that by (rule bet_bs_steps)
  qed
  with bs_CR have "CR (\<lambda>a b. sig a b \<or> bet a b)" by blast
  then show ?thesis by (simp only: wr_eq_sup)
qed

lemmas Theorem_3_16 = wr_CR

text \<open>A consequence of Theorem 3.16 (formalization only): a term has at most one
  \<open>\<longrightarrow>\<^sub>w\<^sub>r\<close>-normal form.  Together with \<open>example_2_2_intro\<close> this gives the example at the
  beginning of Section 2.2: \<open>(\<lambda>y.y)\<circ>((\<lambda>z.z/x)\<cdot>id)\<close> is the normal form of
  \<open>(\<lambda>x.\<lambda>y.y)(\<lambda>z.z)\<close>.\<close>

corollary wr_nf_unique:
  assumes "M \<rightarrow>\<^sub>w\<^sub>r\<^sup>* N1" "M \<rightarrow>\<^sub>w\<^sub>r\<^sup>* N2" "normal wr N1" "normal wr N2"
  shows "N1 = N2"
  using wr_CR assms by (rule CR_normal_unique)

corollary example_2_2_intro_nf:
  assumes "App (Lam x (Lam y (Var y))) (Lam z (Var z)) \<rightarrow>\<^sub>w\<^sub>r\<^sup>* N" "normal wr N"
  shows "N = Comp (Lam y (Var y)) (Extn (Lam z (Var z)) x Id)"
  using assms(1) r_into_rtranclp[of wr, OF example_2_2_intro(1)] assms(2) example_2_2_intro(2)
  by (rule wr_nf_unique)

subsection \<open>Remark 3.16.1: Lemma 3.1 with \<open>R' = \<Rrightarrow>\<^sub>p\<^sub>a\<^sub>r\<close>\<close>

lemma wr_steps_App: "M \<rightarrow>\<^sub>w\<^sub>r\<^sup>* M' \<Longrightarrow> N \<rightarrow>\<^sub>w\<^sub>r\<^sup>* N' \<Longrightarrow> App M N \<rightarrow>\<^sub>w\<^sub>r\<^sup>* App M' N'"
  using wr_steps_plug[of M M' "CAppL Hole N"] wr_steps_plug[of N N' "CAppR M' Hole"]
  by (auto intro: rtranclp_trans)

lemma wr_steps_Lam: "M \<rightarrow>\<^sub>w\<^sub>r\<^sup>* M' \<Longrightarrow> Lam x M \<rightarrow>\<^sub>w\<^sub>r\<^sup>* Lam x M'"
  using wr_steps_plug[of M M' "CLam x Hole"] by simp

lemma wr_steps_Comp: "M \<rightarrow>\<^sub>w\<^sub>r\<^sup>* M' \<Longrightarrow> N \<rightarrow>\<^sub>w\<^sub>r\<^sup>* N' \<Longrightarrow> Comp M N \<rightarrow>\<^sub>w\<^sub>r\<^sup>* Comp M' N'"
  using wr_steps_plug[of M M' "CCompL Hole N"] wr_steps_plug[of N N' "CCompR M' Hole"]
  by (auto intro: rtranclp_trans)

lemma wr_steps_Extn: "M \<rightarrow>\<^sub>w\<^sub>r\<^sup>* M' \<Longrightarrow> N \<rightarrow>\<^sub>w\<^sub>r\<^sup>* N' \<Longrightarrow> Extn M x N \<rightarrow>\<^sub>w\<^sub>r\<^sup>* Extn M' x N'"
  using wr_steps_plug[of M M' "CExtnL Hole x N"] wr_steps_plug[of N N' "CExtnR M' x Hole"]
  by (auto intro: rtranclp_trans)

lemma wr_steps_snf: "M \<rightarrow>\<^sub>w\<^sub>r\<^sup>* snf M"
  by (rule sig_steps_imp_wr_steps[OF sig_steps_snf])

text \<open>\<open>\<Rrightarrow>\<^sub>p\<^sub>a\<^sub>r \<subseteq> \<longrightarrow>\<^sub>w\<^sub>r\<^sup>*\<close>, by induction on the derivation.\<close>

theorem par_imp_wr_steps: "U \<Rrightarrow>\<^sub>p\<^sub>a\<^sub>r V \<Longrightarrow> U \<rightarrow>\<^sub>w\<^sub>r\<^sup>* V"
proof (induction rule: par.induct)
  case (ParVar x)
  show ?case by (rule rtranclp.rtrancl_refl)
next
  case (ParLam U U' x)
  show ?case using ParLam.IH by (rule wr_steps_Lam)
next
  case (ParApp U U' V V')
  show ?case using ParApp.IH by (rule wr_steps_App)
next
  case ParId
  show ?case by (rule rtranclp.rtrancl_refl)
next
  case (ParExtn U U' V V' x)
  show ?case using ParExtn.IH by (rule wr_steps_Extn)
next
  case (ParLamComp U U' V V' x)
  have "Comp (Lam x U) V \<rightarrow>\<^sub>w\<^sub>r\<^sup>* Comp (Lam x U') V'"
    using wr_steps_Lam[OF ParLamComp.IH(1)] ParLamComp.IH(2) by (rule wr_steps_Comp)
  then show ?case using wr_steps_snf by (rule rtranclp_trans)
next
  case (ParVarComp W W' x)
  have "Comp (Var x) W \<rightarrow>\<^sub>w\<^sub>r\<^sup>* Comp (Var x) W'"
    using rtranclp.rtrancl_refl ParVarComp.IH by (rule wr_steps_Comp)
  then show ?case using wr_steps_snf by (rule rtranclp_trans)
next
  case (ParBeta1 U U' V V' x)
  have "App (Lam x U) V \<rightarrow>\<^sub>w\<^sub>r\<^sup>* App (Lam x U') V'"
    using wr_steps_Lam[OF ParBeta1.IH(1)] ParBeta1.IH(2) by (rule wr_steps_App)
  moreover have "App (Lam x U') V' \<rightarrow>\<^sub>w\<^sub>r Comp U' (Extn V' x Id)"
    by (rule wr.Beta2)
  ultimately have "App (Lam x U) V \<rightarrow>\<^sub>w\<^sub>r\<^sup>* Comp U' (Extn V' x Id)"
    by (rule rtranclp.rtrancl_into_rtrancl)
  then show ?case using wr_steps_snf by (rule rtranclp_trans)
next
  case (ParBeta2 W U U' V V' W' x)
  have "App (Comp (Lam x U) W) V \<rightarrow>\<^sub>w\<^sub>r\<^sup>* App (Comp (Lam x U') W') V'"
    using wr_steps_Comp[OF wr_steps_Lam[OF ParBeta2.IH(1)] ParBeta2.IH(3)] ParBeta2.IH(2)
    by (rule wr_steps_App)
  moreover have "App (Comp (Lam x U') W') V' \<rightarrow>\<^sub>w\<^sub>r Comp U' (Extn V' x W')"
    by (rule wr.Beta1)
  ultimately have "App (Comp (Lam x U) W) V \<rightarrow>\<^sub>w\<^sub>r\<^sup>* Comp U' (Extn V' x W')"
    by (rule rtranclp.rtrancl_into_rtrancl)
  then show ?case using wr_steps_snf by (rule rtranclp_trans)
qed

theorem wr_CR_via_par: "CR wr"
proof -
  have "CR par \<longleftrightarrow> CR (\<lambda>a b. sig a b \<or> bet a b)"
  proof (rule interpretation_method)
    show "CR sig" by (rule sig_CR)
    show "SN sig" by (rule sig_SN)
    show "normal sig a \<and> normal sig b" if "a \<Rrightarrow>\<^sub>p\<^sub>a\<^sub>r b" for a b
      using that by (rule par_normal)
    show "(\<lambda>a b. sig a b \<or> bet a b)\<^sup>*\<^sup>* a b" if "a \<Rrightarrow>\<^sub>p\<^sub>a\<^sub>r b" for a b
      using par_imp_wr_steps[OF that] by (simp only: wr_eq_sup)
    show "par\<^sup>*\<^sup>* (nf sig a) (nf sig b)" if "a \<rightarrow>\<^sub>\<beta> b" for a b
      unfolding nf_sig_eq_snf using bet_par_snf[OF that] by (rule r_into_rtranclp)
  qed
  moreover have "CR par" using par_diamond by (rule diamond_imp_CR)
  ultimately have "CR (\<lambda>a b. sig a b \<or> bet a b)" by blast
  then show ?thesis by (simp only: wr_eq_sup)
qed

lemmas Remark_3_16_1 = wr_CR_via_par

declare snf_Comp [simp]

end
