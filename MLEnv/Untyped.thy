theory Untyped
  imports LambdaEnv2_Base.Confluence
begin

section \<open>The untyped calculus \<open>\<lambda>\<^sub>e\<^sub>n\<^sub>v\<close> (Sections 2.1 and 2.2)\<close>

text \<open>
  Definition 1, Definition 2, Theorem 1 and the examples of Sections 2.1 and 2.2, following
  \<^verbatim>\<open>md/2-1.md\<close> and \<^verbatim>\<open>md/2-2-revised.md\<close> (notes G2--G4).  Item numbers are
  those of the paper (Nishizaki, HOSC 13, 2000).

  The terms and the weak reduction \<open>\<longrightarrow>\<^sub>w\<^sub>r\<close> are those of the base session
  \<open>LambdaEnv2_Base\<close> (theories \<open>Untyped_Syntax\<close>, \<open>Weak_Reduction\<close> and \<open>Confluence\<close>,
  copied from the formalization of the previous paper, Publ. RIMS 30, 1994).  This theory
  states Definition 2 again, with the rule names and metavariables of the paper, and proves
  that it is the relation \<open>\<longrightarrow>\<^sub>w\<^sub>r\<close> rule by rule.  Theorem 1 then follows from the
  confluence of \<open>\<longrightarrow>\<^sub>w\<^sub>r\<close> (Theorem 3.16 of the previous paper).
\<close>

subsection \<open>Definition 1: terms\<close>

text \<open>
  The terms are the values of the datatype \<open>trm\<close> of the theory \<open>Untyped_Syntax\<close>:
  \<open>Var x\<close> is the term variable \<open>x\<close>, \<open>Lam x M\<close> is \<open>\<lambda>x.M\<close>, \<open>App M N\<close> is \<open>(M N)\<close>,
  \<open>Id\<close> is \<open>id\<close>, \<open>Extn M x N\<close> is \<open>(M/x)\<cdot>N\<close>, and \<open>Comp M N\<close> is \<open>(M \<circ> N)\<close>.
  Term variables are natural numbers; only their equality is used.
\<close>

text \<open>There is no \<open>\<alpha>\<close>-conversion (Section 2.2): \<open>\<lambda>x.x\<close> and \<open>\<lambda>y.y\<close> are different terms.
  Equality of terms is equality of the values of \<open>trm\<close>.\<close>

lemma Lam_Var_neq: "x \<noteq> y \<Longrightarrow> Lam x (Var x) \<noteq> Lam y (Var y)"
  by simp

subsection \<open>Definition 2: reduction\<close>

text \<open>
  The rules are those of the paper, with rule VarSkip corrected to \<open>y \<circ> ((M/x)\<cdot>N) \<rightarrow>
  y \<circ> N\<close> (note G2).  The substitution rules are Assoc, IdL, IdR, DExtn, VarRef, VarSkip and
  DApp, the beta rules are Beta1 and Beta2, and the contextual rules are AppL, AppR, Lam,
  CompL, CompR, ExtnL and ExtnR.  The arrow of the paper is written \<open>\<rightarrow>\<^sub>e\<^sub>n\<^sub>v\<close>, since
  \<open>\<rightarrow>\<close> denotes function types in the theory \<open>Types\<close>.
\<close>

inductive red :: "trm \<Rightarrow> trm \<Rightarrow> bool" (infix "\<rightarrow>\<^sub>e\<^sub>n\<^sub>v" 50) where
  Assoc: "Comp (Comp L M) N \<rightarrow>\<^sub>e\<^sub>n\<^sub>v Comp L (Comp M N)"
| IdL: "Comp Id M \<rightarrow>\<^sub>e\<^sub>n\<^sub>v M"
| IdR: "Comp M Id \<rightarrow>\<^sub>e\<^sub>n\<^sub>v M"
| DExtn: "Comp (Extn M x N) L \<rightarrow>\<^sub>e\<^sub>n\<^sub>v Extn (Comp M L) x (Comp N L)"
| VarRef: "Comp (Var x) (Extn M x N) \<rightarrow>\<^sub>e\<^sub>n\<^sub>v M"
| VarSkip: "x \<noteq> y \<Longrightarrow> Comp (Var y) (Extn M x N) \<rightarrow>\<^sub>e\<^sub>n\<^sub>v Comp (Var y) N"
| DApp: "Comp (App M N) L \<rightarrow>\<^sub>e\<^sub>n\<^sub>v App (Comp M L) (Comp N L)"
| Beta1: "App (Comp (Lam x M) L) N \<rightarrow>\<^sub>e\<^sub>n\<^sub>v Comp M (Extn N x L)"
| Beta2: "App (Lam x M) N \<rightarrow>\<^sub>e\<^sub>n\<^sub>v Comp M (Extn N x Id)"
| AppL: "M \<rightarrow>\<^sub>e\<^sub>n\<^sub>v M' \<Longrightarrow> App M N \<rightarrow>\<^sub>e\<^sub>n\<^sub>v App M' N"
| AppR: "N \<rightarrow>\<^sub>e\<^sub>n\<^sub>v N' \<Longrightarrow> App M N \<rightarrow>\<^sub>e\<^sub>n\<^sub>v App M N'"
| Lam: "M \<rightarrow>\<^sub>e\<^sub>n\<^sub>v M' \<Longrightarrow> Lam x M \<rightarrow>\<^sub>e\<^sub>n\<^sub>v Lam x M'"
| CompL: "M \<rightarrow>\<^sub>e\<^sub>n\<^sub>v M' \<Longrightarrow> Comp M N \<rightarrow>\<^sub>e\<^sub>n\<^sub>v Comp M' N"
| CompR: "N \<rightarrow>\<^sub>e\<^sub>n\<^sub>v N' \<Longrightarrow> Comp M N \<rightarrow>\<^sub>e\<^sub>n\<^sub>v Comp M N'"
| ExtnL: "M \<rightarrow>\<^sub>e\<^sub>n\<^sub>v M' \<Longrightarrow> Extn M x N \<rightarrow>\<^sub>e\<^sub>n\<^sub>v Extn M' x N"
| ExtnR: "N \<rightarrow>\<^sub>e\<^sub>n\<^sub>v N' \<Longrightarrow> Extn M x N \<rightarrow>\<^sub>e\<^sub>n\<^sub>v Extn M x N'"

abbreviation red_steps :: "trm \<Rightarrow> trm \<Rightarrow> bool" (infix "\<rightarrow>\<^sub>e\<^sub>n\<^sub>v\<^sup>*" 50) where
  "M \<rightarrow>\<^sub>e\<^sub>n\<^sub>v\<^sup>* N \<equiv> red\<^sup>*\<^sup>* M N"

lemmas Definition_2 = red.intros

text \<open>Definition 2 is the weak reduction \<open>\<longrightarrow>\<^sub>w\<^sub>r\<close> of the previous paper: the rules agree
  one by one (rule Assoc is called Ass there).  Each direction is proved by induction on
  the rules, so this also checks the transcription of the sixteen rules.\<close>

lemma red_imp_wr: "M \<rightarrow>\<^sub>e\<^sub>n\<^sub>v N \<Longrightarrow> M \<rightarrow>\<^sub>w\<^sub>r N"
  by (induction rule: red.induct) (auto intro: wr.intros)

lemma wr_imp_red: "M \<rightarrow>\<^sub>w\<^sub>r N \<Longrightarrow> M \<rightarrow>\<^sub>e\<^sub>n\<^sub>v N"
  by (induction rule: wr.induct) (auto intro: red.intros)

theorem red_eq_wr: "red = wr"
  using red_imp_wr wr_imp_red by (intro ext iffI)

lemma red_steps_eq_wr_steps: "M \<rightarrow>\<^sub>e\<^sub>n\<^sub>v\<^sup>* N \<longleftrightarrow> M \<rightarrow>\<^sub>w\<^sub>r\<^sup>* N"
  by (simp only: red_eq_wr)

subsection \<open>The remark after Definition 2 (note G4)\<close>

text \<open>\<open>(\<lambda>x.M) \<circ> N\<close> is not a redex unless \<open>N \<equiv> id\<close> (rule IdR): every step from it is
  IdR, or a step inside \<open>\<lambda>x.M\<close> or inside \<open>N\<close>.  No rule moves the environment \<open>N\<close> into
  the \<open>\<lambda>\<close>-abstraction.\<close>

inductive_cases red_CompE: "Comp M N \<rightarrow>\<^sub>e\<^sub>n\<^sub>v P"
inductive_cases red_LamE: "Lam x M \<rightarrow>\<^sub>e\<^sub>n\<^sub>v P"

lemma red_Comp_Lam:
  assumes "Comp (Lam x M) N \<rightarrow>\<^sub>e\<^sub>n\<^sub>v P"
  shows "(N = Id \<and> P = Lam x M)
    \<or> (\<exists>M'. M \<rightarrow>\<^sub>e\<^sub>n\<^sub>v M' \<and> P = Comp (Lam x M') N)
    \<or> (\<exists>N'. N \<rightarrow>\<^sub>e\<^sub>n\<^sub>v N' \<and> P = Comp (Lam x M) N')"
  using assms by (cases rule: red_CompE) (auto elim: red_LamE)

subsection \<open>Theorem 1: confluence\<close>

theorem red_CR: "CR red"
  by (simp only: red_eq_wr) (rule wr_CR)

theorem red_confluent:
  assumes "M \<rightarrow>\<^sub>e\<^sub>n\<^sub>v\<^sup>* M\<^sub>1" and "M \<rightarrow>\<^sub>e\<^sub>n\<^sub>v\<^sup>* M\<^sub>2"
  shows "\<exists>M'. M\<^sub>1 \<rightarrow>\<^sub>e\<^sub>n\<^sub>v\<^sup>* M' \<and> M\<^sub>2 \<rightarrow>\<^sub>e\<^sub>n\<^sub>v\<^sup>* M'"
  using red_CR assms unfolding CR_def joinable_def by blast

lemmas Theorem_1 = red_confluent

text \<open>No \<open>\<alpha>\<close>-conversion (Section 2.2), at the level of the calculus: \<open>\<lambda>x.x\<close> and \<open>\<lambda>y.y\<close> are
  normal forms, so by Theorem 1 they are not convertible for \<open>x \<noteq> y\<close>.  In particular, no
  term is a common reduct of both.\<close>

lemma normal_red_Lam_Var: "normal red (Lam x (Var x))"
  unfolding red_eq_wr by (intro normal_wr_Lam normal_wr_Var)

lemma Lam_Var_not_convertible:
  assumes "x \<noteq> y"
  shows "\<not> equivclp red (Lam x (Var x)) (Lam y (Var y))"
proof
  assume conv: "equivclp red (Lam x (Var x)) (Lam y (Var y))"
  have "Lam x (Var x) = Lam y (Var y)"
    by (rule CR_conversion_normal[OF red_CR conv normal_red_Lam_Var normal_red_Lam_Var])
  with assms show False by simp
qed

subsection \<open>The examples of Section 2.2\<close>

lemma red_steps_AppR: "N \<rightarrow>\<^sub>e\<^sub>n\<^sub>v\<^sup>* N' \<Longrightarrow> App M N \<rightarrow>\<^sub>e\<^sub>n\<^sub>v\<^sup>* App M N'"
  by (induction rule: rtranclp_induct) (auto intro: rtranclp.rtrancl_into_rtrancl red.AppR)

text \<open>First example: \<open>((\<lambda>y.\<lambda>x.id)M)N\<close> reduces to the environment \<open>(N/x)\<cdot>(M/y)\<cdot>id\<close>
  by Beta2, Beta1 and IdL.  The step Beta2 is inside the function part of the application
  (rule AppL).\<close>

lemma red_example_first_steps:
  "App (App (Lam y (Lam x Id)) M) N \<rightarrow>\<^sub>e\<^sub>n\<^sub>v App (Comp (Lam x Id) (Extn M y Id)) N"
  "App (Comp (Lam x Id) (Extn M y Id)) N \<rightarrow>\<^sub>e\<^sub>n\<^sub>v Comp Id (Extn N x (Extn M y Id))"
  "Comp Id (Extn N x (Extn M y Id)) \<rightarrow>\<^sub>e\<^sub>n\<^sub>v Extn N x (Extn M y Id)"
proof -
  show "App (App (Lam y (Lam x Id)) M) N \<rightarrow>\<^sub>e\<^sub>n\<^sub>v App (Comp (Lam x Id) (Extn M y Id)) N"
    by (rule red.AppL, rule red.Beta2)
  show "App (Comp (Lam x Id) (Extn M y Id)) N \<rightarrow>\<^sub>e\<^sub>n\<^sub>v Comp Id (Extn N x (Extn M y Id))"
    by (rule red.Beta1)
  show "Comp Id (Extn N x (Extn M y Id)) \<rightarrow>\<^sub>e\<^sub>n\<^sub>v Extn N x (Extn M y Id)"
    by (rule red.IdL)
qed

lemma red_example_first:
  "App (App (Lam y (Lam x Id)) M) N \<rightarrow>\<^sub>e\<^sub>n\<^sub>v\<^sup>* Extn N x (Extn M y Id)"
  using red_example_first_steps
  by (meson rtranclp.rtrancl_into_rtrancl rtranclp.rtrancl_refl)

text \<open>Second example: for \<open>x \<noteq> y\<close> (note G3), \<open>(\<lambda>e.(y \<circ> e))((\<lambda>y.\<lambda>x.id)M N)\<close> reduces
  to \<open>M\<close>.  The steps are those of the paper: the first example inside the argument (rule
  AppR), then Beta2, Assoc, VarRef inside the environment of the composition (rule CompR;
  the paper labels the step Var, note G3), VarSkip and VarRef.\<close>

lemma red_example_second_steps:
  assumes "x \<noteq> y"
  shows "App (Lam e (Comp (Var y) (Var e))) (App (App (Lam y (Lam x Id)) M) N)
      \<rightarrow>\<^sub>e\<^sub>n\<^sub>v\<^sup>* App (Lam e (Comp (Var y) (Var e))) (Extn N x (Extn M y Id))"
    and "App (Lam e (Comp (Var y) (Var e))) (Extn N x (Extn M y Id))
      \<rightarrow>\<^sub>e\<^sub>n\<^sub>v Comp (Comp (Var y) (Var e)) (Extn (Extn N x (Extn M y Id)) e Id)"
    and "Comp (Comp (Var y) (Var e)) (Extn (Extn N x (Extn M y Id)) e Id)
      \<rightarrow>\<^sub>e\<^sub>n\<^sub>v Comp (Var y) (Comp (Var e) (Extn (Extn N x (Extn M y Id)) e Id))"
    and "Comp (Var y) (Comp (Var e) (Extn (Extn N x (Extn M y Id)) e Id))
      \<rightarrow>\<^sub>e\<^sub>n\<^sub>v Comp (Var y) (Extn N x (Extn M y Id))"
    and "Comp (Var y) (Extn N x (Extn M y Id)) \<rightarrow>\<^sub>e\<^sub>n\<^sub>v Comp (Var y) (Extn M y Id)"
    and "Comp (Var y) (Extn M y Id) \<rightarrow>\<^sub>e\<^sub>n\<^sub>v M"
proof -
  show "App (Lam e (Comp (Var y) (Var e))) (App (App (Lam y (Lam x Id)) M) N)
      \<rightarrow>\<^sub>e\<^sub>n\<^sub>v\<^sup>* App (Lam e (Comp (Var y) (Var e))) (Extn N x (Extn M y Id))"
    by (rule red_steps_AppR, rule red_example_first)
  show "App (Lam e (Comp (Var y) (Var e))) (Extn N x (Extn M y Id))
      \<rightarrow>\<^sub>e\<^sub>n\<^sub>v Comp (Comp (Var y) (Var e)) (Extn (Extn N x (Extn M y Id)) e Id)"
    by (rule red.Beta2)
  show "Comp (Comp (Var y) (Var e)) (Extn (Extn N x (Extn M y Id)) e Id)
      \<rightarrow>\<^sub>e\<^sub>n\<^sub>v Comp (Var y) (Comp (Var e) (Extn (Extn N x (Extn M y Id)) e Id))"
    by (rule red.Assoc)
  show "Comp (Var y) (Comp (Var e) (Extn (Extn N x (Extn M y Id)) e Id))
      \<rightarrow>\<^sub>e\<^sub>n\<^sub>v Comp (Var y) (Extn N x (Extn M y Id))"
    by (rule red.CompR, rule red.VarRef)
  show "Comp (Var y) (Extn N x (Extn M y Id)) \<rightarrow>\<^sub>e\<^sub>n\<^sub>v Comp (Var y) (Extn M y Id)"
    using assms by (rule red.VarSkip)
  show "Comp (Var y) (Extn M y Id) \<rightarrow>\<^sub>e\<^sub>n\<^sub>v M"
    by (rule red.VarRef)
qed

lemma red_example_second:
  assumes "x \<noteq> y"
  shows "App (Lam e (Comp (Var y) (Var e))) (App (App (Lam y (Lam x Id)) M) N)
    \<rightarrow>\<^sub>e\<^sub>n\<^sub>v\<^sup>* M"
  using red_example_second_steps[OF assms] by (meson rtranclp.rtrancl_into_rtrancl)

text \<open>With the printed rule VarSkip, \<open>y \<circ> ((M'/x)\<cdot>N') \<rightarrow> y \<circ> M'\<close>, the fifth step of the
  second example would lead from \<open>y \<circ> ((N/x)\<cdot>(M/y)\<cdot>id)\<close> to \<open>y \<circ> N\<close>, where \<open>N\<close> is the term
  of the example that is bound to \<open>x\<close>, instead of \<open>y \<circ> ((M/y)\<cdot>id)\<close> (note G2).  The paper
  itself uses the corrected form there.\<close>

end
