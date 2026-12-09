theory Weak_Reduction
  imports Untyped_Syntax ARS
begin

section \<open>Weak reduction of \<open>\<lambda>\<^sub>e\<^sub>n\<^sub>v\<close> (Section 2.2)\<close>

text \<open>
  Definition 2.5 of \<^verbatim>\<open>md-restructured/2-2.md\<close>.  The weak reduction \<open>\<longrightarrow>\<^sub>w\<^sub>r\<close>,
  the \<open>\<sigma>\<close>-reduction \<open>\<longrightarrow>\<^sub>\<sigma>\<close> and the \<open>\<beta>\<close>-reduction \<open>\<longrightarrow>\<^sub>\<beta>\<close> are three separate inductive
  definitions, each with its own compatibility rules (decision 2 of \<^verbatim>\<open>PLAN.md\<close>).
  The rule names are qualified by the relation, e.g. \<open>sig.AppL\<close> is the rule \<open>AppL\<^sub>\<sigma>\<close>.

  The system consisting of the raw terms (Definition 2.0.1) and these reductions is the
  untyped lambda calculus with first-class environments \<open>\<lambda>\<^sub>e\<^sub>n\<^sub>v\<close>.
\<close>

subsection \<open>Definition 2.5: the three reductions\<close>

inductive wr :: "trm \<Rightarrow> trm \<Rightarrow> bool" (infix "\<rightarrow>\<^sub>w\<^sub>r" 50) where
  Ass: "Comp (Comp L M) N \<rightarrow>\<^sub>w\<^sub>r Comp L (Comp M N)"
| IdL: "Comp Id M \<rightarrow>\<^sub>w\<^sub>r M"
| IdR: "Comp M Id \<rightarrow>\<^sub>w\<^sub>r M"
| DExtn: "Comp (Extn L x M) N \<rightarrow>\<^sub>w\<^sub>r Extn (Comp L N) x (Comp M N)"
| VarRef: "Comp (Var x) (Extn M x N) \<rightarrow>\<^sub>w\<^sub>r M"
| VarSkip: "x \<noteq> y \<Longrightarrow> Comp (Var y) (Extn M x N) \<rightarrow>\<^sub>w\<^sub>r Comp (Var y) N"
| DApp: "Comp (App M1 M2) N \<rightarrow>\<^sub>w\<^sub>r App (Comp M1 N) (Comp M2 N)"
| Beta1: "App (Comp (Lam x M) L) N \<rightarrow>\<^sub>w\<^sub>r Comp M (Extn N x L)"
| Beta2: "App (Lam x M) N \<rightarrow>\<^sub>w\<^sub>r Comp M (Extn N x Id)"
| AppL: "M \<rightarrow>\<^sub>w\<^sub>r N \<Longrightarrow> App M L \<rightarrow>\<^sub>w\<^sub>r App N L"
| AppR: "M \<rightarrow>\<^sub>w\<^sub>r N \<Longrightarrow> App L M \<rightarrow>\<^sub>w\<^sub>r App L N"
| Lam: "M \<rightarrow>\<^sub>w\<^sub>r N \<Longrightarrow> Lam x M \<rightarrow>\<^sub>w\<^sub>r Lam x N"
| CompL: "M \<rightarrow>\<^sub>w\<^sub>r N \<Longrightarrow> Comp M L \<rightarrow>\<^sub>w\<^sub>r Comp N L"
| CompR: "M \<rightarrow>\<^sub>w\<^sub>r N \<Longrightarrow> Comp L M \<rightarrow>\<^sub>w\<^sub>r Comp L N"
| ExtnL: "M \<rightarrow>\<^sub>w\<^sub>r N \<Longrightarrow> Extn M x L \<rightarrow>\<^sub>w\<^sub>r Extn N x L"
| ExtnR: "M \<rightarrow>\<^sub>w\<^sub>r N \<Longrightarrow> Extn L x M \<rightarrow>\<^sub>w\<^sub>r Extn L x N"

inductive sig :: "trm \<Rightarrow> trm \<Rightarrow> bool" (infix "\<rightarrow>\<^sub>\<sigma>" 50) where
  Ass: "Comp (Comp L M) N \<rightarrow>\<^sub>\<sigma> Comp L (Comp M N)"
| IdL: "Comp Id M \<rightarrow>\<^sub>\<sigma> M"
| IdR: "Comp M Id \<rightarrow>\<^sub>\<sigma> M"
| DExtn: "Comp (Extn L x M) N \<rightarrow>\<^sub>\<sigma> Extn (Comp L N) x (Comp M N)"
| VarRef: "Comp (Var x) (Extn M x N) \<rightarrow>\<^sub>\<sigma> M"
| VarSkip: "x \<noteq> y \<Longrightarrow> Comp (Var y) (Extn M x N) \<rightarrow>\<^sub>\<sigma> Comp (Var y) N"
| DApp: "Comp (App M1 M2) N \<rightarrow>\<^sub>\<sigma> App (Comp M1 N) (Comp M2 N)"
| AppL: "M \<rightarrow>\<^sub>\<sigma> N \<Longrightarrow> App M L \<rightarrow>\<^sub>\<sigma> App N L"
| AppR: "M \<rightarrow>\<^sub>\<sigma> N \<Longrightarrow> App L M \<rightarrow>\<^sub>\<sigma> App L N"
| Lam: "M \<rightarrow>\<^sub>\<sigma> N \<Longrightarrow> Lam x M \<rightarrow>\<^sub>\<sigma> Lam x N"
| CompL: "M \<rightarrow>\<^sub>\<sigma> N \<Longrightarrow> Comp M L \<rightarrow>\<^sub>\<sigma> Comp N L"
| CompR: "M \<rightarrow>\<^sub>\<sigma> N \<Longrightarrow> Comp L M \<rightarrow>\<^sub>\<sigma> Comp L N"
| ExtnL: "M \<rightarrow>\<^sub>\<sigma> N \<Longrightarrow> Extn M x L \<rightarrow>\<^sub>\<sigma> Extn N x L"
| ExtnR: "M \<rightarrow>\<^sub>\<sigma> N \<Longrightarrow> Extn L x M \<rightarrow>\<^sub>\<sigma> Extn L x N"

inductive bet :: "trm \<Rightarrow> trm \<Rightarrow> bool" (infix "\<rightarrow>\<^sub>\<beta>" 50) where
  Beta1: "App (Comp (Lam x M) L) N \<rightarrow>\<^sub>\<beta> Comp M (Extn N x L)"
| Beta2: "App (Lam x M) N \<rightarrow>\<^sub>\<beta> Comp M (Extn N x Id)"
| AppL: "M \<rightarrow>\<^sub>\<beta> N \<Longrightarrow> App M L \<rightarrow>\<^sub>\<beta> App N L"
| AppR: "M \<rightarrow>\<^sub>\<beta> N \<Longrightarrow> App L M \<rightarrow>\<^sub>\<beta> App L N"
| Lam: "M \<rightarrow>\<^sub>\<beta> N \<Longrightarrow> Lam x M \<rightarrow>\<^sub>\<beta> Lam x N"
| CompL: "M \<rightarrow>\<^sub>\<beta> N \<Longrightarrow> Comp M L \<rightarrow>\<^sub>\<beta> Comp N L"
| CompR: "M \<rightarrow>\<^sub>\<beta> N \<Longrightarrow> Comp L M \<rightarrow>\<^sub>\<beta> Comp L N"
| ExtnL: "M \<rightarrow>\<^sub>\<beta> N \<Longrightarrow> Extn M x L \<rightarrow>\<^sub>\<beta> Extn N x L"
| ExtnR: "M \<rightarrow>\<^sub>\<beta> N \<Longrightarrow> Extn L x M \<rightarrow>\<^sub>\<beta> Extn L x N"

abbreviation wr_steps :: "trm \<Rightarrow> trm \<Rightarrow> bool" (infix "\<rightarrow>\<^sub>w\<^sub>r\<^sup>*" 50) where
  "M \<rightarrow>\<^sub>w\<^sub>r\<^sup>* N \<equiv> wr\<^sup>*\<^sup>* M N"

abbreviation sig_steps :: "trm \<Rightarrow> trm \<Rightarrow> bool" (infix "\<rightarrow>\<^sub>\<sigma>\<^sup>*" 50) where
  "M \<rightarrow>\<^sub>\<sigma>\<^sup>* N \<equiv> sig\<^sup>*\<^sup>* M N"

abbreviation bet_steps :: "trm \<Rightarrow> trm \<Rightarrow> bool" (infix "\<rightarrow>\<^sub>\<beta>\<^sup>*" 50) where
  "M \<rightarrow>\<^sub>\<beta>\<^sup>* N \<equiv> bet\<^sup>*\<^sup>* M N"

lemmas Definition_2_5 = wr.intros sig.intros bet.intros

subsection \<open>Remark 2.5.1: \<open>\<longrightarrow>\<^sub>w\<^sub>r = \<longrightarrow>\<^sub>\<sigma> \<union> \<longrightarrow>\<^sub>\<beta>\<close>\<close>

text \<open>
  With separate inductive definitions this is a fact to be proved.  Its proof also checks
  that the three definitions agree rule by rule.
\<close>

lemma sig_imp_wr: "M \<rightarrow>\<^sub>\<sigma> N \<Longrightarrow> M \<rightarrow>\<^sub>w\<^sub>r N"
  by (induction rule: sig.induct) (auto intro: wr.intros)

lemma bet_imp_wr: "M \<rightarrow>\<^sub>\<beta> N \<Longrightarrow> M \<rightarrow>\<^sub>w\<^sub>r N"
  by (induction rule: bet.induct) (auto intro: wr.intros)

lemma wr_imp_sig_or_bet: "M \<rightarrow>\<^sub>w\<^sub>r N \<Longrightarrow> M \<rightarrow>\<^sub>\<sigma> N \<or> M \<rightarrow>\<^sub>\<beta> N"
  by (induction rule: wr.induct) (auto intro: sig.intros bet.intros)

theorem wr_eq_sig_or_bet: "M \<rightarrow>\<^sub>w\<^sub>r N \<longleftrightarrow> M \<rightarrow>\<^sub>\<sigma> N \<or> M \<rightarrow>\<^sub>\<beta> N"
  using sig_imp_wr bet_imp_wr wr_imp_sig_or_bet by blast

lemma wr_eq_sup: "wr = (\<lambda>M N. sig M N \<or> bet M N)"
  using wr_eq_sig_or_bet by blast

lemmas Remark_2_5_1 = wr_eq_sig_or_bet

lemma sig_steps_imp_wr_steps: "M \<rightarrow>\<^sub>\<sigma>\<^sup>* N \<Longrightarrow> M \<rightarrow>\<^sub>w\<^sub>r\<^sup>* N"
  by (induction rule: rtranclp_induct) (auto intro: rtranclp.rtrancl_into_rtrancl sig_imp_wr)

lemma bet_steps_imp_wr_steps: "M \<rightarrow>\<^sub>\<beta>\<^sup>* N \<Longrightarrow> M \<rightarrow>\<^sub>w\<^sub>r\<^sup>* N"
  by (induction rule: rtranclp_induct) (auto intro: rtranclp.rtrancl_into_rtrancl bet_imp_wr)

subsection \<open>Definition 2.7: contexts, and Proposition 2.6\<close>

text \<open>A context \<open>L[ ]\<close> is a term with one hole.  Filling the hole is a purely syntactic
  replacement; since there are no binders in the sense of \<open>\<alpha>\<close>-conversion, variable capture
  is not an issue.  The Quickcheck plugins are disabled, as for \<open>trm\<close> (theory
  \<open>Untyped_Syntax\<close>).\<close>

datatype (plugins del: "quickcheck") ctx =
    Hole
  | CAppL ctx trm
  | CAppR trm ctx
  | CLam var ctx
  | CCompL ctx trm
  | CCompR trm ctx
  | CExtnL ctx var trm
  | CExtnR trm var ctx

primrec plug :: "ctx \<Rightarrow> trm \<Rightarrow> trm" where
  "plug Hole M = M"
| "plug (CAppL C N) M = App (plug C M) N"
| "plug (CAppR N C) M = App N (plug C M)"
| "plug (CLam x C) M = Lam x (plug C M)"
| "plug (CCompL C N) M = Comp (plug C M) N"
| "plug (CCompR N C) M = Comp N (plug C M)"
| "plug (CExtnL C x N) M = Extn (plug C M) x N"
| "plug (CExtnR N x C) M = Extn N x (plug C M)"

lemmas Definition_2_7 = plug.simps

text \<open>Proposition 2.6, for each of the three reductions.\<close>

lemma wr_plug: "M \<rightarrow>\<^sub>w\<^sub>r M' \<Longrightarrow> plug C M \<rightarrow>\<^sub>w\<^sub>r plug C M'"
  by (induction C) (auto intro: wr.intros)

lemma sig_plug: "M \<rightarrow>\<^sub>\<sigma> M' \<Longrightarrow> plug C M \<rightarrow>\<^sub>\<sigma> plug C M'"
  by (induction C) (auto intro: sig.intros)

lemma bet_plug: "M \<rightarrow>\<^sub>\<beta> M' \<Longrightarrow> plug C M \<rightarrow>\<^sub>\<beta> plug C M'"
  by (induction C) (auto intro: bet.intros)

lemmas Proposition_2_6 = wr_plug sig_plug bet_plug

text \<open>Compatibility of the reflexive transitive closures.\<close>

lemma steps_plug:
  assumes "\<And>M M'. R M M' \<Longrightarrow> R (plug C M) (plug C M')"
  shows "R\<^sup>*\<^sup>* M M' \<Longrightarrow> R\<^sup>*\<^sup>* (plug C M) (plug C M')"
  by (induction rule: rtranclp_induct) (auto intro: rtranclp.rtrancl_into_rtrancl assms)

lemma wr_steps_plug: "M \<rightarrow>\<^sub>w\<^sub>r\<^sup>* M' \<Longrightarrow> plug C M \<rightarrow>\<^sub>w\<^sub>r\<^sup>* plug C M'"
  using steps_plug[of wr C] wr_plug by blast

lemma sig_steps_plug: "M \<rightarrow>\<^sub>\<sigma>\<^sup>* M' \<Longrightarrow> plug C M \<rightarrow>\<^sub>\<sigma>\<^sup>* plug C M'"
  using steps_plug[of sig C] sig_plug by blast

lemma bet_steps_plug: "M \<rightarrow>\<^sub>\<beta>\<^sup>* M' \<Longrightarrow> plug C M \<rightarrow>\<^sub>\<beta>\<^sup>* plug C M'"
  using steps_plug[of bet C] bet_plug by blast

text \<open>Frequently used instances of the compatibility of \<open>\<rightarrow>\<^sub>\<sigma>\<^sup>*\<close>.\<close>

lemma sig_steps_App:
  "M \<rightarrow>\<^sub>\<sigma>\<^sup>* M' \<Longrightarrow> N \<rightarrow>\<^sub>\<sigma>\<^sup>* N' \<Longrightarrow> App M N \<rightarrow>\<^sub>\<sigma>\<^sup>* App M' N'"
  using sig_steps_plug[of M M' "CAppL Hole N"] sig_steps_plug[of N N' "CAppR M' Hole"]
  by (auto intro: rtranclp_trans)

lemma sig_steps_Lam: "M \<rightarrow>\<^sub>\<sigma>\<^sup>* M' \<Longrightarrow> Lam x M \<rightarrow>\<^sub>\<sigma>\<^sup>* Lam x M'"
  using sig_steps_plug[of M M' "CLam x Hole"] by simp

lemma sig_steps_Comp:
  "M \<rightarrow>\<^sub>\<sigma>\<^sup>* M' \<Longrightarrow> N \<rightarrow>\<^sub>\<sigma>\<^sup>* N' \<Longrightarrow> Comp M N \<rightarrow>\<^sub>\<sigma>\<^sup>* Comp M' N'"
  using sig_steps_plug[of M M' "CCompL Hole N"] sig_steps_plug[of N N' "CCompR M' Hole"]
  by (auto intro: rtranclp_trans)

lemma sig_steps_Extn:
  "M \<rightarrow>\<^sub>\<sigma>\<^sup>* M' \<Longrightarrow> N \<rightarrow>\<^sub>\<sigma>\<^sup>* N' \<Longrightarrow> Extn M x N \<rightarrow>\<^sub>\<sigma>\<^sup>* Extn M' x N'"
  using sig_steps_plug[of M M' "CExtnL Hole x N"] sig_steps_plug[of N N' "CExtnR M' x Hole"]
  by (auto intro: rtranclp_trans)

subsection \<open>The examples of Section 2.2\<close>

text \<open>First example: \<open>((\<lambda>y.\<lambda>x.id)M)N\<close> reduces to the environment \<open>(N/x)\<cdot>(M/y)\<cdot>id\<close>,
  by Beta2, Beta1 and IdL.\<close>

lemma example_2_2_first_steps:
  "App (App (Lam y (Lam x Id)) M) N \<rightarrow>\<^sub>w\<^sub>r App (Comp (Lam x Id) (Extn M y Id)) N"
  "App (Comp (Lam x Id) (Extn M y Id)) N \<rightarrow>\<^sub>w\<^sub>r Comp Id (Extn N x (Extn M y Id))"
  "Comp Id (Extn N x (Extn M y Id)) \<rightarrow>\<^sub>w\<^sub>r Extn N x (Extn M y Id)"
  by (auto intro: wr.intros)

lemma example_2_2_first:
  "App (App (Lam y (Lam x Id)) M) N \<rightarrow>\<^sub>w\<^sub>r\<^sup>* Extn N x (Extn M y Id)"
  using example_2_2_first_steps
  by (meson rtranclp.rtrancl_into_rtrancl rtranclp.rtrancl_refl)

text \<open>
  Second example: \<open>(\<lambda>e.(y\<circ>e))((\<lambda>y.\<lambda>x.id)MN)\<close> reduces to \<open>M\<close>.  The step VarSkip needs
  \<open>x \<noteq> y\<close>, which the paper assumes implicitly.  The steps are those displayed in the paper:
  the first example inside the argument, then Beta2, Ass, VarRef, VarSkip and VarRef.
\<close>

lemma example_2_2_second_steps:
  assumes "x \<noteq> y"
  shows "App (Lam e (Comp (Var y) (Var e))) (App (App (Lam y (Lam x Id)) M) N)
      \<rightarrow>\<^sub>w\<^sub>r\<^sup>* App (Lam e (Comp (Var y) (Var e))) (Extn N x (Extn M y Id))"
    and "App (Lam e (Comp (Var y) (Var e))) (Extn N x (Extn M y Id))
      \<rightarrow>\<^sub>w\<^sub>r Comp (Comp (Var y) (Var e)) (Extn (Extn N x (Extn M y Id)) e Id)"
    and "Comp (Comp (Var y) (Var e)) (Extn (Extn N x (Extn M y Id)) e Id)
      \<rightarrow>\<^sub>w\<^sub>r Comp (Var y) (Comp (Var e) (Extn (Extn N x (Extn M y Id)) e Id))"
    and "Comp (Var y) (Comp (Var e) (Extn (Extn N x (Extn M y Id)) e Id))
      \<rightarrow>\<^sub>w\<^sub>r Comp (Var y) (Extn N x (Extn M y Id))"
    and "Comp (Var y) (Extn N x (Extn M y Id)) \<rightarrow>\<^sub>w\<^sub>r Comp (Var y) (Extn M y Id)"
    and "Comp (Var y) (Extn M y Id) \<rightarrow>\<^sub>w\<^sub>r M"
proof -
  show "App (Lam e (Comp (Var y) (Var e))) (App (App (Lam y (Lam x Id)) M) N)
      \<rightarrow>\<^sub>w\<^sub>r\<^sup>* App (Lam e (Comp (Var y) (Var e))) (Extn N x (Extn M y Id))"
    using wr_steps_plug[OF example_2_2_first, of "CAppR (Lam e (Comp (Var y) (Var e))) Hole"]
    by simp
  show "App (Lam e (Comp (Var y) (Var e))) (Extn N x (Extn M y Id))
      \<rightarrow>\<^sub>w\<^sub>r Comp (Comp (Var y) (Var e)) (Extn (Extn N x (Extn M y Id)) e Id)"
    by (rule wr.Beta2)
  show "Comp (Comp (Var y) (Var e)) (Extn (Extn N x (Extn M y Id)) e Id)
      \<rightarrow>\<^sub>w\<^sub>r Comp (Var y) (Comp (Var e) (Extn (Extn N x (Extn M y Id)) e Id))"
    by (rule wr.Ass)
  show "Comp (Var y) (Comp (Var e) (Extn (Extn N x (Extn M y Id)) e Id))
      \<rightarrow>\<^sub>w\<^sub>r Comp (Var y) (Extn N x (Extn M y Id))"
    by (intro wr.CompR wr.VarRef)
  show "Comp (Var y) (Extn N x (Extn M y Id)) \<rightarrow>\<^sub>w\<^sub>r Comp (Var y) (Extn M y Id)"
    using assms by (rule wr.VarSkip)
  show "Comp (Var y) (Extn M y Id) \<rightarrow>\<^sub>w\<^sub>r M"
    by (rule wr.VarRef)
qed

lemma example_2_2_second:
  assumes "x \<noteq> y"
  shows "App (Lam e (Comp (Var y) (Var e))) (App (App (Lam y (Lam x Id)) M) N) \<rightarrow>\<^sub>w\<^sub>r\<^sup>* M"
  using example_2_2_second_steps[OF assms] by (meson rtranclp.rtrancl_into_rtrancl)

subsection \<open>Normal terms of \<open>\<longrightarrow>\<^sub>w\<^sub>r\<close>, and the example at the beginning of Section 2.2\<close>

inductive_cases wr_VarE: "Var x \<rightarrow>\<^sub>w\<^sub>r N"
inductive_cases wr_IdE: "Id \<rightarrow>\<^sub>w\<^sub>r N"
inductive_cases wr_LamE: "Lam x M \<rightarrow>\<^sub>w\<^sub>r N"
inductive_cases wr_ExtnE: "Extn M x L \<rightarrow>\<^sub>w\<^sub>r N"
inductive_cases wr_CompLamE: "Comp (Lam x M) L \<rightarrow>\<^sub>w\<^sub>r N"

lemma normal_wr_Var: "normal wr (Var x)"
  by (auto simp: normal_def elim: wr_VarE)

lemma normal_wr_Id: "normal wr Id"
  by (auto simp: normal_def elim: wr_IdE)

lemma normal_wr_Lam: "normal wr M \<Longrightarrow> normal wr (Lam x M)"
  by (auto simp: normal_def elim: wr_LamE)

lemma normal_wr_Extn: "normal wr M \<Longrightarrow> normal wr L \<Longrightarrow> normal wr (Extn M x L)"
  by (auto simp: normal_def elim: wr_ExtnE)

lemma normal_wr_Comp_Lam:
  "normal wr M \<Longrightarrow> normal wr L \<Longrightarrow> L \<noteq> Id \<Longrightarrow> normal wr (Comp (Lam x M) L)"
  by (auto simp: normal_def elim!: wr_CompLamE wr_LamE)

text \<open>
  The example at the beginning of Section 2.2: \<open>(\<lambda>y.y)\<circ>((\<lambda>z.z/x)\<cdot>id)\<close> is the normal form
  of \<open>(\<lambda>x.\<lambda>y.y)(\<lambda>z.z)\<close>.  The term reduces to it by Beta2, and it is normal, since
  \<open>(\<lambda>y.y)\<circ>N\<close> is not reducible at the root.  By Theorem 3.16 it is the only normal form of
  the term (\<open>example_2_2_intro_nf\<close> in the theory \<open>Confluence\<close>).
\<close>

lemma example_2_2_intro:
  "App (Lam x (Lam y (Var y))) (Lam z (Var z))
     \<rightarrow>\<^sub>w\<^sub>r Comp (Lam y (Var y)) (Extn (Lam z (Var z)) x Id)"
  "normal wr (Comp (Lam y (Var y)) (Extn (Lam z (Var z)) x Id))"
proof -
  show "App (Lam x (Lam y (Var y))) (Lam z (Var z))
      \<rightarrow>\<^sub>w\<^sub>r Comp (Lam y (Var y)) (Extn (Lam z (Var z)) x Id)"
    by (rule wr.Beta2)
  show "normal wr (Comp (Lam y (Var y)) (Extn (Lam z (Var z)) x Id))"
    by (rule normal_wr_Comp_Lam)
      (simp_all add: normal_wr_Var normal_wr_Id normal_wr_Lam normal_wr_Extn)
qed

end
