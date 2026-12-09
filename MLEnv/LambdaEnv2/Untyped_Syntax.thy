theory Untyped_Syntax
  imports Main
begin

section \<open>Syntax of the untyped calculus \<open>\<lambda>\<^sub>e\<^sub>n\<^sub>v\<close> (Section 2.1)\<close>

text \<open>
  This theory formalizes Definition 2.0.1 [Raw Terms] and Definition 2.4 [Length of Term]
  of \<^verbatim>\<open>md-restructured/2-1.md\<close>.

  Term variables are natural numbers (decision 1 of \<^verbatim>\<open>PLAN.md\<close>).  Only equality
  of variables is ever used; no arithmetic on variables occurs anywhere.

  There is no \<open>\<alpha>\<close>-equivalence in this calculus (\<^verbatim>\<open>PLAN.md\<close>, Section 0).  Raw terms
  are the values of the following first-order datatype, and equality of terms is equality
  of these values.  In particular, the variable \<open>x\<close> of \<open>Lam x M\<close> is not a binder in the
  sense of \<open>\<alpha>\<close>-conversion: \<open>Lam x M\<close> and \<open>Lam y M\<close> are different terms for \<open>x \<noteq> y\<close>.
\<close>

type_synonym var = nat

text \<open>Definition 2.0.1.  \<open>Extn M x N\<close> is the environment extension \<open>(M/x)\<cdot>N\<close> and
  \<open>Comp M N\<close> is the environment composition \<open>M \<circ> N\<close>.

  The Quickcheck plugins of the datatype package are disabled for this datatype, and likewise
  for \<open>ctx\<close>, \<open>evar\<close> and \<open>axiom\<close> in the theories \<open>Weak_Reduction\<close>, \<open>Types\<close> and
  \<open>Translation\<close>.  For these datatypes the plugins would add code equations of test
  generators that are asserted by \<open>Skip_Proof.cheat_tac\<close>; with the plugins disabled, no
  theorem of the session depends on an oracle.  Quickcheck is not used in this
  formalization.\<close>

datatype (plugins del: "quickcheck") trm =
    Var var
  | Lam var trm
  | App trm trm
  | Id
  | Extn trm var trm
  | Comp trm trm

text \<open>Definition 2.4 [Length of Term] (cf. Lemma 3.3).\<close>

fun tlength :: "trm \<Rightarrow> nat" where
  "tlength (Var x) = 1"
| "tlength (App M N) = tlength M + tlength N + 1"
| "tlength (Lam x M) = tlength M * 2"
| "tlength (Comp M N) = tlength M * (tlength N + 1)"
| "tlength Id = 1"
| "tlength (Extn M x N) = tlength M + tlength N + 1"

lemma tlength_pos [simp]: "0 < tlength M"
  by (induction M) simp_all

lemma tlength_ge_1 [simp]: "Suc 0 \<le> tlength M"
  using tlength_pos[of M] by linarith

text \<open>Aliases with the numbers of the original paper.\<close>

lemmas Definition_2_4 = tlength.simps

end
