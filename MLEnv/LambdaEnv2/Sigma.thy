theory Sigma
  imports Weak_Reduction
begin

section \<open>\<open>\<sigma>\<close>-reduction: termination, confluence, and \<open>\<sigma>\<close>-normal forms\<close>

text \<open>
  Lemmas 3.3, 3.4, 3.5 and 3.7 of \<^verbatim>\<open>md-restructured/3.md\<close>.  Lemma 3.4 is proved
  with a computable \<open>\<sigma>\<close>-normal-form function \<open>snf\<close> (decision 3 of \<^verbatim>\<open>PLAN.md\<close>):
  every \<open>\<sigma>\<close>-step preserves \<open>snf\<close>.  The function \<open>snf\<close> is the \<open>\<sigma>(M)\<close> of Section 3.
\<close>

subsection \<open>Lemma 3.3: termination of \<open>\<sigma>\<close>\<close>

lemma sig_tlength_decrease: "M \<rightarrow>\<^sub>\<sigma> N \<Longrightarrow> tlength N < tlength M"
proof (induction rule: sig.induct)
  case (Ass L M N)
  have eq: "(tlength M + 1) * (tlength N + 1) = tlength M * (tlength N + 1) + tlength N + 1"
    by (simp add: algebra_simps)
  have "tlength M * (tlength N + 1) + 1 < (tlength M + 1) * (tlength N + 1)"
    using eq tlength_pos[of N] by linarith
  then have "tlength L * (tlength M * (tlength N + 1) + 1)
      < tlength L * ((tlength M + 1) * (tlength N + 1))"
    using tlength_pos[of L] by (rule mult_strict_left_mono)
  then show ?case
    by (simp only: tlength.simps mult.assoc)
next
  case (DExtn L x M N)
  then show ?case
    using tlength_pos[of N] by (simp add: algebra_simps)
next
  case (DApp M1 M2 N)
  then show ?case
    using tlength_pos[of N] by (simp add: algebra_simps)
next
  case (CompL M N L)
  have "tlength N * (tlength L + 1) < tlength M * (tlength L + 1)"
    using CompL.IH by (rule mult_strict_right_mono) simp
  then show ?case
    by (simp only: tlength.simps)
next
  case (CompR M N L)
  have "tlength L * (tlength N + 1) < tlength L * (tlength M + 1)"
    using CompR.IH tlength_pos[of L] by (intro mult_strict_left_mono) simp_all
  then show ?case
    by (simp only: tlength.simps)
qed simp_all

theorem sig_SN: "SN sig"
  using sig_tlength_decrease by (rule SN_by_measure)

lemmas Lemma_3_3 = sig_SN

lemma sig_steps_tlength: "M \<rightarrow>\<^sub>\<sigma>\<^sup>* N \<Longrightarrow> tlength N \<le> tlength M"
  by (induction rule: rtranclp_induct) (auto dest: sig_tlength_decrease)

subsection \<open>The \<open>\<sigma>\<close>-normal-form function\<close>

fun is_extn :: "trm \<Rightarrow> bool" where
  "is_extn (Extn M x N) = True"
| "is_extn _ = False"

text \<open>\<open>var_nf x W\<close> is \<open>\<sigma>(x\<circ>W)\<close> for a \<open>\<sigma>\<close>-normal \<open>W\<close>: the variable \<open>x\<close> is looked up in \<open>W\<close>.\<close>

fun var_nf :: "var \<Rightarrow> trm \<Rightarrow> trm" where
  "var_nf x Id = Var x"
| "var_nf x (Extn M y N) = (if x = y then M else var_nf x N)"
| "var_nf x W = Comp (Var x) W"

text \<open>\<open>comp_nf U V\<close> is \<open>\<sigma>(U\<circ>V)\<close> for \<open>\<sigma>\<close>-normal \<open>U\<close> and \<open>V\<close>.\<close>

function comp_nf :: "trm \<Rightarrow> trm \<Rightarrow> trm" where
  "comp_nf (Var x) V = var_nf x V"
| "comp_nf (Lam x U) V = (if V = Id then Lam x U else Comp (Lam x U) V)"
| "comp_nf (App U1 U2) V = App (comp_nf U1 V) (comp_nf U2 V)"
| "comp_nf Id V = V"
| "comp_nf (Extn U1 x U2) V = Extn (comp_nf U1 V) x (comp_nf U2 V)"
| "comp_nf (Comp U1 U2) V = comp_nf U1 (comp_nf U2 V)"
  by pat_completeness auto
termination
  by (relation "measure (\<lambda>(U, V). size U)") auto

text \<open>\<open>snf M\<close> is the \<open>\<sigma>\<close>-normal form \<open>\<sigma>(M)\<close> of \<open>M\<close>.\<close>

fun snf :: "trm \<Rightarrow> trm" where
  "snf (Var x) = Var x"
| "snf (Lam x M) = Lam x (snf M)"
| "snf (App M N) = App (snf M) (snf N)"
| "snf Id = Id"
| "snf (Extn M x N) = Extn (snf M) x (snf N)"
| "snf (Comp M N) = comp_nf (snf M) (snf N)"

subsection \<open>The grammar of Lemma 3.7\<close>

inductive NF :: "trm \<Rightarrow> bool" where
  NF_Id: "NF Id"
| NF_Extn: "NF U1 \<Longrightarrow> NF U2 \<Longrightarrow> NF (Extn U1 x U2)"
| NF_Var: "NF (Var x)"
| NF_App: "NF U1 \<Longrightarrow> NF U2 \<Longrightarrow> NF (App U1 U2)"
| NF_Lam: "NF U \<Longrightarrow> NF (Lam x U)"
| NF_LamComp: "NF U1 \<Longrightarrow> NF U2 \<Longrightarrow> U2 \<noteq> Id \<Longrightarrow> NF (Comp (Lam x U1) U2)"
| NF_VarComp: "NF W \<Longrightarrow> W \<noteq> Id \<Longrightarrow> \<not> is_extn W \<Longrightarrow> NF (Comp (Var x) W)"

inductive_cases NF_ExtnE [elim!]: "NF (Extn U1 x U2)"
inductive_cases NF_AppE [elim!]: "NF (App U1 U2)"
inductive_cases NF_LamE [elim!]: "NF (Lam x U)"
inductive_cases NF_CompE: "NF (Comp U V)"

lemma var_nf_other: "W \<noteq> Id \<Longrightarrow> \<not> is_extn W \<Longrightarrow> var_nf x W = Comp (Var x) W"
  by (cases W) auto

lemma NF_var_nf: "NF V \<Longrightarrow> NF (var_nf x V)"
proof (induction x V rule: var_nf.induct)
  case (2 x M y N)
  then show ?case by auto
qed (auto intro: NF.intros)

lemma NF_comp_nf: "NF U \<Longrightarrow> NF V \<Longrightarrow> NF (comp_nf U V)"
proof (induction arbitrary: V rule: NF.induct)
  case NF_Id
  then show ?case by simp
next
  case (NF_Extn U1 U2 x)
  then show ?case by (auto intro: NF.intros)
next
  case (NF_Var x)
  then show ?case by (simp add: NF_var_nf)
next
  case (NF_App U1 U2)
  then show ?case by (auto intro: NF.intros)
next
  case (NF_Lam U x)
  then show ?case by (auto intro: NF.intros)
next
  case (NF_LamComp U1 U2 x)
  have "NF (comp_nf U2 V)"
    using NF_LamComp by blast
  then show ?case
    using NF_LamComp.hyps(1) by (auto intro: NF.intros)
next
  case (NF_VarComp W x)
  have "NF (comp_nf W V)"
    using NF_VarComp by blast
  then show ?case
    by (simp add: NF_var_nf)
qed

lemma NF_snf: "NF (snf M)"
  by (induction M) (auto intro: NF.intros NF_comp_nf)

lemma snf_NF: "NF U \<Longrightarrow> snf U = U"
  by (induction rule: NF.induct) (auto simp: var_nf_other)

lemma snf_snf [simp]: "snf (snf M) = snf M"
  using NF_snf snf_NF by blast

subsection \<open>Algebraic properties of \<open>comp_nf\<close>\<close>

lemma var_nf_comp_nf: "comp_nf (var_nf x M) N = var_nf x (comp_nf M N)"
  by (induction x M rule: var_nf.induct) auto

lemma comp_nf_assoc: "comp_nf (comp_nf L M) N = comp_nf L (comp_nf M N)"
proof (induction L arbitrary: M N)
  case (Var x)
  then show ?case by (simp add: var_nf_comp_nf)
next
  case (Lam x U)
  then show ?case by auto
qed simp_all

lemma comp_nf_Id_right: "NF U \<Longrightarrow> comp_nf U Id = U"
  by (induction rule: NF.induct) (auto simp: var_nf_other)

lemma comp_nf_NF_Comp: "NF (Comp U V) \<Longrightarrow> comp_nf U V = Comp U V"
  by (erule NF_CompE) (auto simp: var_nf_other)

lemma snf_Comp_NF: "NF U \<Longrightarrow> NF V \<Longrightarrow> snf (Comp U V) = comp_nf U V"
  by (simp add: snf_NF)

subsection \<open>Every term \<open>\<sigma>\<close>-reduces to its \<open>snf\<close>\<close>

lemma var_nf_steps: "NF V \<Longrightarrow> Comp (Var x) V \<rightarrow>\<^sub>\<sigma>\<^sup>* var_nf x V"
proof (induction x V rule: var_nf.induct)
  case (1 x)
  then show ?case
    by (auto intro: sig.IdR)
next
  case (2 x M y N)
  show ?case
  proof (cases "x = y")
    case True
    then show ?thesis
      by (auto intro: sig.VarRef)
  next
    case False
    then have "Comp (Var x) (Extn M y N) \<rightarrow>\<^sub>\<sigma> Comp (Var x) N"
      by (intro sig.VarSkip) auto
    moreover have "Comp (Var x) N \<rightarrow>\<^sub>\<sigma>\<^sup>* var_nf x N"
      using 2 False by auto
    ultimately show ?thesis
      using False by (auto intro: converse_rtranclp_into_rtranclp)
  qed
qed auto

lemma comp_nf_steps: "NF U \<Longrightarrow> NF V \<Longrightarrow> Comp U V \<rightarrow>\<^sub>\<sigma>\<^sup>* comp_nf U V"
proof (induction arbitrary: V rule: NF.induct)
  case NF_Id
  then show ?case
    by (auto intro: sig.IdL)
next
  case (NF_Extn U1 U2 x)
  have "Comp (Extn U1 x U2) V \<rightarrow>\<^sub>\<sigma> Extn (Comp U1 V) x (Comp U2 V)"
    by (rule sig.DExtn)
  moreover have "Extn (Comp U1 V) x (Comp U2 V) \<rightarrow>\<^sub>\<sigma>\<^sup>* Extn (comp_nf U1 V) x (comp_nf U2 V)"
    using NF_Extn by (auto intro: sig_steps_Extn)
  ultimately show ?case
    by (auto intro: converse_rtranclp_into_rtranclp)
next
  case (NF_Var x)
  then show ?case
    by (simp add: var_nf_steps)
next
  case (NF_App U1 U2)
  have "Comp (App U1 U2) V \<rightarrow>\<^sub>\<sigma> App (Comp U1 V) (Comp U2 V)"
    by (rule sig.DApp)
  moreover have "App (Comp U1 V) (Comp U2 V) \<rightarrow>\<^sub>\<sigma>\<^sup>* App (comp_nf U1 V) (comp_nf U2 V)"
    using NF_App by (auto intro: sig_steps_App)
  ultimately show ?case
    by (auto intro: converse_rtranclp_into_rtranclp)
next
  case (NF_Lam U x)
  then show ?case
    by (auto intro: sig.IdR)
next
  case (NF_LamComp U1 U2 x)
  have "Comp (Comp (Lam x U1) U2) V \<rightarrow>\<^sub>\<sigma> Comp (Lam x U1) (Comp U2 V)"
    by (rule sig.Ass)
  moreover have "Comp (Lam x U1) (Comp U2 V) \<rightarrow>\<^sub>\<sigma>\<^sup>* Comp (Lam x U1) (comp_nf U2 V)"
    using NF_LamComp by (auto intro: sig_steps_Comp)
  moreover have "Comp (Lam x U1) (comp_nf U2 V) \<rightarrow>\<^sub>\<sigma>\<^sup>* comp_nf (Lam x U1) (comp_nf U2 V)"
    by (auto intro: sig.IdR)
  ultimately show ?case
    by (auto intro: converse_rtranclp_into_rtranclp rtranclp_trans)
next
  case (NF_VarComp W x)
  have "Comp (Comp (Var x) W) V \<rightarrow>\<^sub>\<sigma> Comp (Var x) (Comp W V)"
    by (rule sig.Ass)
  moreover have "Comp (Var x) (Comp W V) \<rightarrow>\<^sub>\<sigma>\<^sup>* Comp (Var x) (comp_nf W V)"
    using NF_VarComp by (auto intro: sig_steps_Comp)
  moreover have "Comp (Var x) (comp_nf W V) \<rightarrow>\<^sub>\<sigma>\<^sup>* var_nf x (comp_nf W V)"
    using NF_VarComp by (auto intro: var_nf_steps NF_comp_nf)
  ultimately show ?case
    by (auto intro: converse_rtranclp_into_rtranclp rtranclp_trans)
qed

theorem sig_steps_snf: "M \<rightarrow>\<^sub>\<sigma>\<^sup>* snf M"
proof (induction M)
  case (Lam x M)
  then show ?case by (simp add: sig_steps_Lam)
next
  case (App M N)
  then show ?case by (simp add: sig_steps_App)
next
  case (Extn M x N)
  then show ?case by (simp add: sig_steps_Extn)
next
  case (Comp M N)
  have "Comp M N \<rightarrow>\<^sub>\<sigma>\<^sup>* Comp (snf M) (snf N)"
    using Comp by (rule sig_steps_Comp)
  moreover have "Comp (snf M) (snf N) \<rightarrow>\<^sub>\<sigma>\<^sup>* comp_nf (snf M) (snf N)"
    by (rule comp_nf_steps[OF NF_snf NF_snf])
  ultimately show ?case
    by (simp add: rtranclp_trans)
qed simp_all

subsection \<open>Every \<open>\<sigma>\<close>-step preserves \<open>snf\<close>\<close>

theorem sig_snf_eq: "M \<rightarrow>\<^sub>\<sigma> N \<Longrightarrow> snf M = snf N"
proof (induction rule: sig.induct)
  case (Ass L M N)
  then show ?case by (simp add: comp_nf_assoc)
next
  case (IdR M)
  then show ?case by (simp add: comp_nf_Id_right NF_snf)
qed simp_all

lemma sig_steps_snf_eq: "M \<rightarrow>\<^sub>\<sigma>\<^sup>* N \<Longrightarrow> snf M = snf N"
  by (induction rule: rtranclp_induct) (auto dest: sig_snf_eq)

subsection \<open>Lemma 3.7: the syntactic characterization of \<open>\<sigma>\<close>-normal terms\<close>

inductive_cases sig_VarE [elim!]: "Var x \<rightarrow>\<^sub>\<sigma> N"
inductive_cases sig_IdE [elim!]: "Id \<rightarrow>\<^sub>\<sigma> N"
inductive_cases sig_LamE [elim!]: "Lam x M \<rightarrow>\<^sub>\<sigma> N"
inductive_cases sig_AppE [elim!]: "App M1 M2 \<rightarrow>\<^sub>\<sigma> N"
inductive_cases sig_ExtnE [elim!]: "Extn M1 x M2 \<rightarrow>\<^sub>\<sigma> N"
inductive_cases sig_CompE: "Comp M1 M2 \<rightarrow>\<^sub>\<sigma> N"

lemma NF_imp_normal: "NF U \<Longrightarrow> normal sig U"
proof (induction rule: NF.induct)
  case (NF_LamComp U1 U2 x)
  show ?case
  proof (rule normalI)
    fix N
    show "\<not> Comp (Lam x U1) U2 \<rightarrow>\<^sub>\<sigma> N"
    proof
      assume "Comp (Lam x U1) U2 \<rightarrow>\<^sub>\<sigma> N"
      then show False
        using NF_LamComp by (cases rule: sig_CompE) (auto simp: normal_def)
    qed
  qed
next
  case (NF_VarComp W x)
  show ?case
  proof (rule normalI)
    fix N
    show "\<not> Comp (Var x) W \<rightarrow>\<^sub>\<sigma> N"
    proof
      assume "Comp (Var x) W \<rightarrow>\<^sub>\<sigma> N"
      then show False
        using NF_VarComp by (cases rule: sig_CompE) (auto simp: normal_def)
    qed
  qed
qed (auto simp: normal_def)

lemma normal_sig_Lam: "normal sig (Lam x M) \<Longrightarrow> normal sig M"
  unfolding normal_def by (blast intro: sig.Lam)

lemma normal_sig_App: "normal sig (App M1 M2) \<Longrightarrow> normal sig M1 \<and> normal sig M2"
  unfolding normal_def by (blast intro: sig.AppL sig.AppR)

lemma normal_sig_Extn: "normal sig (Extn M1 x M2) \<Longrightarrow> normal sig M1 \<and> normal sig M2"
  unfolding normal_def by (blast intro: sig.ExtnL sig.ExtnR)

lemma normal_sig_Comp: "normal sig (Comp M1 M2) \<Longrightarrow> normal sig M1 \<and> normal sig M2"
  unfolding normal_def by (blast intro: sig.CompL sig.CompR)

lemma normal_imp_NF: "normal sig U \<Longrightarrow> NF U"
proof (induction U)
  case (Var x)
  show ?case by (rule NF.intros)
next
  case (Lam x U)
  have "normal sig U"
    using Lam.prems by (rule normal_sig_Lam)
  then have "NF U"
    by (rule Lam.IH)
  then show ?case
    by (rule NF.intros)
next
  case (App U1 U2)
  have "normal sig U1" "normal sig U2"
    using normal_sig_App[OF App.prems] by simp_all
  then have "NF U1" "NF U2"
    using App.IH by simp_all
  then show ?case
    by (rule NF.intros)
next
  case Id
  show ?case by (rule NF.intros)
next
  case (Extn U1 x U2)
  have "normal sig U1" "normal sig U2"
    using normal_sig_Extn[OF Extn.prems] by simp_all
  then have "NF U1" "NF U2"
    using Extn.IH by simp_all
  then show ?case
    by (rule NF.intros)
next
  case (Comp U1 U2)
  have n1: "normal sig U1" and n2: "normal sig U2"
    using normal_sig_Comp[OF Comp.prems] by simp_all
  have nf1: "NF U1" and nf2: "NF U2"
    using Comp.IH n1 n2 by simp_all
  have no_step: "\<not> Comp U1 U2 \<rightarrow>\<^sub>\<sigma> N" for N
    using Comp.prems by (rule normalD)
  have "U2 \<noteq> Id"
  proof
    assume "U2 = Id"
    then have "Comp U1 U2 \<rightarrow>\<^sub>\<sigma> U1"
      by (simp add: sig.IdR)
    then show False
      using no_step by blast
  qed
  show ?case
  proof (cases U1)
    case (Var x)
    have "\<not> is_extn U2"
    proof
      assume "is_extn U2"
      then obtain M y N where U2: "U2 = Extn M y N"
        by (cases U2) auto
      show False
      proof (cases "x = y")
        case True
        then have "Comp U1 U2 \<rightarrow>\<^sub>\<sigma> M"
          using Var U2 by (simp add: sig.VarRef)
        then show False
          using no_step by blast
      next
        case False
        then have "y \<noteq> x" by simp
        then have "Comp U1 U2 \<rightarrow>\<^sub>\<sigma> Comp (Var x) N"
          using Var U2 by (simp add: sig.VarSkip)
        then show False
          using no_step by blast
      qed
    qed
    then show ?thesis
      using Var nf2 \<open>U2 \<noteq> Id\<close> by (simp add: NF.NF_VarComp)
  next
    case (Lam x P)
    have "NF P"
      using nf1 Lam by blast
    then show ?thesis
      using Lam nf2 \<open>U2 \<noteq> Id\<close> by (simp add: NF.NF_LamComp)
  next
    case (App M1 M2)
    then have "Comp U1 U2 \<rightarrow>\<^sub>\<sigma> App (Comp M1 U2) (Comp M2 U2)"
      by (simp add: sig.DApp)
    then show ?thesis
      using no_step by blast
  next
    case Id
    then have "Comp U1 U2 \<rightarrow>\<^sub>\<sigma> U2"
      by (simp add: sig.IdL)
    then show ?thesis
      using no_step by blast
  next
    case (Extn M1 y M2)
    then have "Comp U1 U2 \<rightarrow>\<^sub>\<sigma> Extn (Comp M1 U2) y (Comp M2 U2)"
      by (simp add: sig.DExtn)
    then show ?thesis
      using no_step by blast
  next
    case (Comp M1 M2)
    then have "Comp U1 U2 \<rightarrow>\<^sub>\<sigma> Comp M1 (Comp M2 U2)"
      by (simp add: sig.Ass)
    then show ?thesis
      using no_step by blast
  qed
qed

theorem NF_iff_normal: "NF U \<longleftrightarrow> normal sig U"
  using NF_imp_normal normal_imp_NF by blast

lemmas Lemma_3_7 = NF_iff_normal

subsection \<open>Lemmas 3.4 and 3.5: local confluence and confluence of \<open>\<sigma>\<close>\<close>

theorem sig_WCR: "WCR sig"
  unfolding WCR_def
proof (intro allI impI)
  fix M N1 N2
  assume "M \<rightarrow>\<^sub>\<sigma> N1" "M \<rightarrow>\<^sub>\<sigma> N2"
  then have "snf N1 = snf N2"
    using sig_snf_eq by metis
  then show "joinable sig N1 N2"
    using sig_steps_snf[of N1] sig_steps_snf[of N2] by (auto intro: joinableI)
qed

lemmas Lemma_3_4 = sig_WCR

text \<open>Lemma 3.5 follows from Lemmas 3.3 and 3.4 by Newman's lemma, as in the paper.\<close>

theorem sig_CR: "CR sig"
  using Newman[OF sig_SN sig_WCR] .

lemmas Lemma_3_5 = sig_CR

text \<open>\<open>snf\<close> is the \<open>\<sigma>\<close>-normal form \<open>\<sigma>(M)\<close>, i.e. the \<open>R\<^sub>1(M)\<close> of Lemma 3.1 for \<open>R\<^sub>1 = \<longrightarrow>\<^sub>\<sigma>\<close>.\<close>

theorem nf_sig_eq_snf: "nf sig M = snf M"
  using nf_unique[OF sig_CR sig_SN sig_steps_snf] NF_imp_normal[OF NF_snf] by blast

lemma sig_steps_normal_eq_snf: "M \<rightarrow>\<^sub>\<sigma>\<^sup>* N \<Longrightarrow> normal sig N \<Longrightarrow> N = snf M"
  using sig_steps_snf_eq snf_NF normal_imp_NF by metis

lemma tlength_snf: "tlength (snf M) \<le> tlength M"
  using sig_steps_tlength[OF sig_steps_snf] .

text \<open>
  The remark after Lemma 3.5: \<open>\<sigma>(C[M]) = \<sigma>(C[\<sigma>(M)])\<close> for every context \<open>C[ ]\<close>.  In
  particular \<open>\<sigma>\<close> commutes with application, abstraction and extension, since no
  substitution rule has one of them at the root of its left-hand side.  For \<open>snf\<close> these
  are its defining equations; here they are stated for the \<open>\<sigma>\<close>-normal form \<open>nf sig\<close>.
\<close>

lemma nf_sig_plug: "nf sig (plug C M) = nf sig (plug C (nf sig M))"
  unfolding nf_sig_eq_snf by (rule sig_steps_snf_eq[OF sig_steps_plug[OF sig_steps_snf]])

lemma nf_sig_App: "nf sig (App M N) = App (nf sig M) (nf sig N)"
  by (simp add: nf_sig_eq_snf)

lemma nf_sig_Lam: "nf sig (Lam x M) = Lam x (nf sig M)"
  by (simp add: nf_sig_eq_snf)

lemma nf_sig_Extn: "nf sig (Extn M x N) = Extn (nf sig M) x (nf sig N)"
  by (simp add: nf_sig_eq_snf)

end
