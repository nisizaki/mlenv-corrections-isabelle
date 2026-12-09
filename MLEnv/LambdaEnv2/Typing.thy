theory Typing
  imports Types Weak_Reduction
begin

section \<open>Typing of \<open>\<lambda>\<^sub>e\<^sub>n\<^sub>v\<^sup>\<rightarrow>\<close> (Section 4.2)\<close>

text \<open>
  Definition 2.8 [Type Judgement and Typing Rules], Definition 2.9 with the example of a type
  inference tree, and Theorem 2.10 [Subject Reduction Property] of
  \<^verbatim>\<open>md-restructured/4-2-revised2.md\<close>.  This is part 2: the rules Lam and Extn are changed
  (notes F1–F5).  The terms are the raw terms of \<open>\<lambda>\<^sub>e\<^sub>n\<^sub>v\<close> and the reduction is the weak
  reduction \<open>\<longrightarrow>\<^sub>w\<^sub>r\<close> (Section 4).
\<close>

subsection \<open>Definition 2.8: type judgements and typing rules\<close>

text \<open>
  \<open>E \<turnstile> M : A\<close> is the type judgement \<open>E \<turnstile> M : A\<close>, for an environment type \<open>E\<close>, a term
  \<open>M\<close> and a type \<open>A\<close>.  The rule names are those of the paper (\<open>typing.Var\<close> and so on).

  Definition 2.8 supposes that every environment type occurring in the rules is valid.  This
  is made explicit as side conditions.  Var requires that \<open>{x:A}E\<close> is a valid environment type
  (\<open>valid_ext x A E\<close>, which includes \<open>x \<notin> dom(E)\<close>), and Id that \<open>E\<close> is valid.

  In the new rules Lam and Extn (notes F1 and F2), the environment type \<open>{x:C}E\<close>, respectively
  the type \<open>{x:C}E'\<close> of \<open>N\<close>, already binds \<open>x\<close>.  The premise of Lam, respectively the
  conclusion of Extn, replaces this binding by \<open>x:A\<close>.  Lam requires \<open>valid_ext x C E\<close>: the type
  \<open>C\<close> occurs only in the conclusion (note F3).  Extn requires \<open>valid_ext x A E'\<close>, which makes
  \<open>E'\<close> the environment type without the binding of \<open>x\<close>.  In App and Comp every environment
  type is one of a premise.  The environment types of all derivable judgements are valid
  (\<open>typing_valid\<close>).

  The system consisting of \<open>\<lambda>\<^sub>e\<^sub>n\<^sub>v\<close> (the raw terms and the reductions of Definition 2.5), the
  types of Definition 2.1 and the typing rules below is the simply typed lambda calculus with
  first-class environments \<open>\<lambda>\<^sub>e\<^sub>n\<^sub>v\<^sup>\<rightarrow>\<close> (Definition 2.8).
\<close>

inductive typing :: "envty \<Rightarrow> trm \<Rightarrow> ty \<Rightarrow> bool" ("_ \<turnstile> _ : _" [51, 51, 51] 50) where
  Var: "valid_ext x A E \<Longrightarrow> \<lbrace>x : A\<rbrace> E \<turnstile> Var x : A"
| App: "E \<turnstile> M : A \<rightarrow> B \<Longrightarrow> E \<turnstile> N : A \<Longrightarrow> E \<turnstile> App M N : B"
| Lam: "\<lbrace>x : A\<rbrace> E \<turnstile> M : B \<Longrightarrow> valid_ext x C E \<Longrightarrow> \<lbrace>x : C\<rbrace> E \<turnstile> Lam x M : A \<rightarrow> B"
| Id: "valid_env E \<Longrightarrow> E \<turnstile> Id : TEnv E"
| Comp: "E \<turnstile> N : TEnv E' \<Longrightarrow> E' \<turnstile> M : A \<Longrightarrow> E \<turnstile> Comp M N : A"
| Extn: "E \<turnstile> M : A \<Longrightarrow> E \<turnstile> N : TEnv (\<lbrace>x : C\<rbrace> E') \<Longrightarrow> valid_ext x A E' \<Longrightarrow>
    E \<turnstile> Extn M x N : TEnv (\<lbrace>x : A\<rbrace> E')"

lemmas Definition_2_8 = typing.intros

inductive_cases typing_AppE: "E \<turnstile> App M N : A"
inductive_cases typing_IdE: "E \<turnstile> Id : A"
inductive_cases typing_CompE: "E \<turnstile> Comp M N : A"

text \<open>The inversions of the new rules Lam and Extn.\<close>

lemma typing_LamE:
  assumes "E \<turnstile> Lam x M : T"
  obtains A B C E\<^sub>0 where "E = \<lbrace>x : C\<rbrace> E\<^sub>0" and "T = A \<rightarrow> B" and "\<lbrace>x : A\<rbrace> E\<^sub>0 \<turnstile> M : B"
    and "valid_ext x C E\<^sub>0"
  using assms by (cases rule: typing.cases) (auto intro: that)

lemma typing_ExtnE:
  assumes "E \<turnstile> Extn M x N : T"
  obtains A C E' where "T = TEnv (\<lbrace>x : A\<rbrace> E')" and "E \<turnstile> M : A" and "E \<turnstile> N : TEnv (\<lbrace>x : C\<rbrace> E')"
    and "valid_ext x A E'"
  using assms by (cases rule: typing.cases) (auto intro: that)

text \<open>The environment types and types of derivable judgements are valid.\<close>

theorem typing_valid: "E \<turnstile> M : A \<Longrightarrow> valid_env E \<and> valid_ty A"
  by (induction rule: typing.induct) (auto simp: valid_ext_iff valid_env_ext)

lemma typing_valid_env: "E \<turnstile> M : A \<Longrightarrow> valid_env E"
  using typing_valid by blast

text \<open>Replacing the type bound to \<open>x\<close> by a valid type keeps an extension valid (note F3).\<close>

lemma valid_ext_replace: "valid_ext x C E \<Longrightarrow> valid_ty A \<Longrightarrow> valid_ext x A E"
  by (simp add: valid_ext_iff)

text \<open>The rule Var, read with the identification of environment types up to the order of
  bindings: \<open>x\<close> has type \<open>A\<close> in every valid environment type that binds \<open>x\<close> to \<open>A\<close>.\<close>

lemma typing_Var_iff: "E \<turnstile> Var x : A \<longleftrightarrow> valid_env E \<and> elookup E x = Some A"
proof
  assume "E \<turnstile> Var x : A"
  then show "valid_env E \<and> elookup E x = Some A"
    by cases (auto simp: valid_ext_def)
next
  assume "valid_env E \<and> elookup E x = Some A"
  then have v: "valid_env E" and l: "elookup E x = Some A" by simp_all
  have "valid_ext x A (env_drop x E)"
    unfolding valid_ext_def env_ext_drop[OF l] using v by simp
  then have "\<lbrace>x : A\<rbrace> (env_drop x E) \<turnstile> Var x : A" by (rule typing.Var)
  then show "E \<turnstile> Var x : A" unfolding env_ext_drop[OF l] .
qed

text \<open>No rule adds a binding for a new variable (note F3): an abstraction \<open>\<lambda>x.M\<close> is typed only
  in an environment type that binds \<open>x\<close>, and an extension \<open>(M/x)\<cdot>N\<close> only when the type of
  \<open>N\<close> binds \<open>x\<close>.\<close>

lemma typing_Lam_binds: "E \<turnstile> Lam x M : A \<Longrightarrow> x |\<in>| edom E"
  by (erule typing_LamE) simp

lemma typing_Extn_binds:
  assumes "E \<turnstile> Extn M x N : A"
  shows "\<exists>E'. E \<turnstile> N : TEnv E' \<and> x |\<in>| edom E'"
  using assms by (rule typing_ExtnE) auto

subsection \<open>Definition 2.9 and the example of a type inference tree\<close>

text \<open>A type inference tree is a derivation of \<open>typing\<close>; it is represented implicitly by the
  inductive predicate (\<^verbatim>\<open>PLAN.md\<close>, 2.7).\<close>

definition typed :: "trm \<Rightarrow> bool" where
  "typed M \<longleftrightarrow> (\<exists>E A. E \<turnstile> M : A)"

lemmas Definition_2_9 = typed_def

text \<open>
  The example (note F4): \<open>\<lambda>x.\<lambda>y.id\<close>, which corresponds to the Scheme expression
  \<^verbatim>\<open>(lambda (x) (lambda (y) (the-environment)))\<close>, is typed under \<open>{y:\<beta>'}{x:\<alpha>'}\<rho>\<^sub>X\<close> with
  \<open>{x, y} \<subseteq> X\<close>: the environment type already binds \<open>x\<close> and \<open>y\<close>, with arbitrary types.
  The environment type \<open>\<rho>\<^sub>X\<close> without bindings is \<open>Env fmempty (EVar X n)\<close>.  The paper takes \<open>x\<close> and \<open>y\<close> to be
  different variables.  The three judgements are those of the tree, from the leaf (Id) to the
  root (Lam, Lam).
\<close>

lemma example_2_9_tree:
  fixes \<alpha> \<beta> \<alpha>' \<beta>' :: tvar
  assumes "x \<noteq> y" and "{|x, y|} |\<subseteq>| X"
  shows "\<lbrace>y : TVar \<beta>\<rbrace> \<lbrace>x : TVar \<alpha>\<rbrace> Env fmempty (EVar X n)
      \<turnstile> Id : TEnv (\<lbrace>y : TVar \<beta>\<rbrace> \<lbrace>x : TVar \<alpha>\<rbrace> Env fmempty (EVar X n))"
    and "\<lbrace>y : TVar \<beta>'\<rbrace> \<lbrace>x : TVar \<alpha>\<rbrace> Env fmempty (EVar X n)
      \<turnstile> Lam y Id : TVar \<beta> \<rightarrow> TEnv (\<lbrace>y : TVar \<beta>\<rbrace> \<lbrace>x : TVar \<alpha>\<rbrace> Env fmempty (EVar X n))"
    and "\<lbrace>y : TVar \<beta>'\<rbrace> \<lbrace>x : TVar \<alpha>'\<rbrace> Env fmempty (EVar X n)
      \<turnstile> Lam x (Lam y Id) : TVar \<alpha> \<rightarrow> TVar \<beta> \<rightarrow> TEnv (\<lbrace>y : TVar \<beta>\<rbrace> \<lbrace>x : TVar \<alpha>\<rbrace> Env fmempty (EVar X n))"
proof -
  let ?\<rho> = "Env fmempty (EVar X n)"
  have v2: "valid_ext y (TVar \<beta>') (\<lbrace>x : TVar \<alpha>\<rbrace> ?\<rho>)"
    using assms by (auto simp: valid_ext_iff)
  have v1: "valid_ext x (TVar \<alpha>') (\<lbrace>y : TVar \<beta>'\<rbrace> ?\<rho>)"
    using assms by (auto simp: valid_ext_iff)
  have "valid_env (\<lbrace>y : TVar \<beta>\<rbrace> \<lbrace>x : TVar \<alpha>\<rbrace> ?\<rho>)"
    using assms by (auto simp: valid_env_ext)
  then show t1: "\<lbrace>y : TVar \<beta>\<rbrace> \<lbrace>x : TVar \<alpha>\<rbrace> ?\<rho> \<turnstile> Id : TEnv (\<lbrace>y : TVar \<beta>\<rbrace> \<lbrace>x : TVar \<alpha>\<rbrace> ?\<rho>)"
    by (rule typing.Id)
  show t2: "\<lbrace>y : TVar \<beta>'\<rbrace> \<lbrace>x : TVar \<alpha>\<rbrace> ?\<rho>
      \<turnstile> Lam y Id : TVar \<beta> \<rightarrow> TEnv (\<lbrace>y : TVar \<beta>\<rbrace> \<lbrace>x : TVar \<alpha>\<rbrace> ?\<rho>)"
    using t1 v2 by (rule typing.Lam)
  have "\<lbrace>x : TVar \<alpha>\<rbrace> \<lbrace>y : TVar \<beta>'\<rbrace> ?\<rho>
      \<turnstile> Lam y Id : TVar \<beta> \<rightarrow> TEnv (\<lbrace>y : TVar \<beta>\<rbrace> \<lbrace>x : TVar \<alpha>\<rbrace> ?\<rho>)"
    using t2 assms(1) by (simp add: fmupd_reorder_neq)
  then have "\<lbrace>x : TVar \<alpha>'\<rbrace> \<lbrace>y : TVar \<beta>'\<rbrace> ?\<rho>
      \<turnstile> Lam x (Lam y Id) : TVar \<alpha> \<rightarrow> TVar \<beta> \<rightarrow> TEnv (\<lbrace>y : TVar \<beta>\<rbrace> \<lbrace>x : TVar \<alpha>\<rbrace> ?\<rho>)"
    using v1 by (rule typing.Lam)
  then show "\<lbrace>y : TVar \<beta>'\<rbrace> \<lbrace>x : TVar \<alpha>'\<rbrace> ?\<rho>
      \<turnstile> Lam x (Lam y Id) : TVar \<alpha> \<rightarrow> TVar \<beta> \<rightarrow> TEnv (\<lbrace>y : TVar \<beta>\<rbrace> \<lbrace>x : TVar \<alpha>\<rbrace> ?\<rho>)"
    using assms(1) by (simp add: fmupd_reorder_neq)
qed

corollary example_2_9_typed: "x \<noteq> y \<Longrightarrow> typed (Lam x (Lam y Id))"
  unfolding typed_def using example_2_9_tree(3)[of x y "{|x, y|}"] by blast

subsection \<open>Theorem 2.10: subject reduction\<close>

text \<open>By induction on the derivation of \<open>M\<^sub>1 \<longrightarrow>\<^sub>w\<^sub>r M\<^sub>2\<close>, for all \<open>E\<close> and \<open>A\<close>, as in the
  paper.  Each case inverts the typing of \<open>M\<^sub>1\<close> and rebuilds a typing of \<open>M\<^sub>2\<close>.  The cases
  DExtn, VarRef, VarSkip, Beta1 and Beta2 follow the proof rewritten in note F5.  The
  compatibility cases Lam, ExtnL and ExtnR, which the paper proves ``similarly to the case of
  AppL'', also invert the new rules.\<close>

lemma subject_reduction_aux: "M\<^sub>1 \<rightarrow>\<^sub>w\<^sub>r M\<^sub>2 \<Longrightarrow> E \<turnstile> M\<^sub>1 : A \<Longrightarrow> E \<turnstile> M\<^sub>2 : A"
proof (induction arbitrary: E A rule: wr.induct)
  case (Ass L M N)
  from Ass.prems obtain E1 where N: "E \<turnstile> N : TEnv E1" and LM: "E1 \<turnstile> Comp L M : A"
    by (rule typing_CompE)
  from LM obtain E2 where M: "E1 \<turnstile> M : TEnv E2" and L: "E2 \<turnstile> L : A"
    by (rule typing_CompE)
  have "E \<turnstile> Comp M N : TEnv E2" using N M by (rule typing.Comp)
  then show ?case using L by (rule typing.Comp)
next
  case (IdL M)
  from IdL.prems obtain E1 where M: "E \<turnstile> M : TEnv E1" and I: "E1 \<turnstile> Id : A"
    by (rule typing_CompE)
  from I have "A = TEnv E1" by (rule typing_IdE)
  with M show ?case by simp
next
  case (IdR M)
  from IdR.prems obtain E1 where I: "E \<turnstile> Id : TEnv E1" and M: "E1 \<turnstile> M : A"
    by (rule typing_CompE)
  from I have "TEnv E1 = TEnv E" by (rule typing_IdE)
  with M show ?case by simp
next
  case (DExtn L x M N)
  from DExtn.prems obtain E1 where N: "E \<turnstile> N : TEnv E1" and X: "E1 \<turnstile> Extn L x M : A"
    by (rule typing_CompE)
  from X obtain B C E2 where A: "A = TEnv (\<lbrace>x : B\<rbrace> E2)" and L: "E1 \<turnstile> L : B"
    and M: "E1 \<turnstile> M : TEnv (\<lbrace>x : C\<rbrace> E2)" and v: "valid_ext x B E2"
    by (rule typing_ExtnE)
  have "E \<turnstile> Comp L N : B" using N L by (rule typing.Comp)
  moreover have "E \<turnstile> Comp M N : TEnv (\<lbrace>x : C\<rbrace> E2)" using N M by (rule typing.Comp)
  ultimately show ?case unfolding A using v by (rule typing.Extn)
next
  case (VarRef x M N)
  from VarRef.prems obtain E1 where X: "E \<turnstile> Extn M x N : TEnv E1" and V: "E1 \<turnstile> Var x : A"
    by (rule typing_CompE)
  from X obtain B C E2 where E1: "TEnv E1 = TEnv (\<lbrace>x : B\<rbrace> E2)" and M: "E \<turnstile> M : B"
    and N: "E \<turnstile> N : TEnv (\<lbrace>x : C\<rbrace> E2)" and v: "valid_ext x B E2"
    by (rule typing_ExtnE)
  from V have "elookup E1 x = Some A" by (simp add: typing_Var_iff)
  with E1 have "A = B" by simp
  with M show ?case by simp
next
  case (VarSkip x y M N)
  from VarSkip.prems obtain E1 where X: "E \<turnstile> Extn M x N : TEnv E1" and V: "E1 \<turnstile> Var y : A"
    by (rule typing_CompE)
  from X obtain B C E2 where E1: "TEnv E1 = TEnv (\<lbrace>x : B\<rbrace> E2)" and M: "E \<turnstile> M : B"
    and N: "E \<turnstile> N : TEnv (\<lbrace>x : C\<rbrace> E2)" and v: "valid_ext x B E2"
    by (rule typing_ExtnE)
  from V have "elookup E1 y = Some A" by (simp add: typing_Var_iff)
  with E1 VarSkip.hyps have "elookup (\<lbrace>x : C\<rbrace> E2) y = Some A" by simp
  moreover have "valid_env (\<lbrace>x : C\<rbrace> E2)" using typing_valid[OF N] by simp
  ultimately have "\<lbrace>x : C\<rbrace> E2 \<turnstile> Var y : A" by (simp add: typing_Var_iff)
  with N show ?case by (rule typing.Comp)
next
  case (DApp M1 M2 N)
  from DApp.prems obtain E1 where N: "E \<turnstile> N : TEnv E1" and P: "E1 \<turnstile> App M1 M2 : A"
    by (rule typing_CompE)
  from P obtain B where M1: "E1 \<turnstile> M1 : B \<rightarrow> A" and M2: "E1 \<turnstile> M2 : B"
    by (rule typing_AppE)
  have "E \<turnstile> Comp M1 N : B \<rightarrow> A" using N M1 by (rule typing.Comp)
  moreover have "E \<turnstile> Comp M2 N : B" using N M2 by (rule typing.Comp)
  ultimately show ?case by (rule typing.App)
next
  case (Beta1 x M L N)
  from Beta1.prems obtain B where F: "E \<turnstile> Comp (Lam x M) L : B \<rightarrow> A" and N: "E \<turnstile> N : B"
    by (rule typing_AppE)
  from F obtain E1 where L: "E \<turnstile> L : TEnv E1" and Lm: "E1 \<turnstile> Lam x M : B \<rightarrow> A"
    by (rule typing_CompE)
  from Lm obtain B' C' C E0 where E1: "E1 = \<lbrace>x : C\<rbrace> E0" and eq: "B \<rightarrow> A = B' \<rightarrow> C'"
    and M: "\<lbrace>x : B'\<rbrace> E0 \<turnstile> M : C'" and v: "valid_ext x C E0"
    by (rule typing_LamE)
  from eq M have M': "\<lbrace>x : B\<rbrace> E0 \<turnstile> M : A" by simp
  have v': "valid_ext x B E0"
    using v typing_valid[OF N] by (simp add: valid_ext_iff)
  have "E \<turnstile> Extn N x L : TEnv (\<lbrace>x : B\<rbrace> E0)" using N L[unfolded E1] v' by (rule typing.Extn)
  then show ?case using M' by (rule typing.Comp)
next
  case (Beta2 x M N)
  from Beta2.prems obtain B where F: "E \<turnstile> Lam x M : B \<rightarrow> A" and N: "E \<turnstile> N : B"
    by (rule typing_AppE)
  from F obtain B' C' C E0 where E: "E = \<lbrace>x : C\<rbrace> E0" and eq: "B \<rightarrow> A = B' \<rightarrow> C'"
    and M: "\<lbrace>x : B'\<rbrace> E0 \<turnstile> M : C'" and v: "valid_ext x C E0"
    by (rule typing_LamE)
  from eq M have M': "\<lbrace>x : B\<rbrace> E0 \<turnstile> M : A" by simp
  have v': "valid_ext x B E0"
    using v typing_valid[OF N] by (simp add: valid_ext_iff)
  have "valid_env (\<lbrace>x : C\<rbrace> E0)" using v by (simp add: valid_ext_def)
  then have I: "\<lbrace>x : C\<rbrace> E0 \<turnstile> Id : TEnv (\<lbrace>x : C\<rbrace> E0)" by (rule typing.Id)
  have "\<lbrace>x : C\<rbrace> E0 \<turnstile> Extn N x Id : TEnv (\<lbrace>x : B\<rbrace> E0)"
    using N[unfolded E] I v' by (rule typing.Extn)
  then have "\<lbrace>x : C\<rbrace> E0 \<turnstile> Comp M (Extn N x Id) : A" using M' by (rule typing.Comp)
  then show ?case unfolding E .
next
  case (AppL M N L)
  from AppL.prems obtain B where M: "E \<turnstile> M : B \<rightarrow> A" and L: "E \<turnstile> L : B"
    by (rule typing_AppE)
  have "E \<turnstile> N : B \<rightarrow> A" using M by (rule AppL.IH)
  then show ?case using L by (rule typing.App)
next
  case (AppR M N L)
  from AppR.prems obtain B where L: "E \<turnstile> L : B \<rightarrow> A" and M: "E \<turnstile> M : B"
    by (rule typing_AppE)
  have "E \<turnstile> N : B" using M by (rule AppR.IH)
  with L show ?case by (rule typing.App)
next
  case (Lam M N x)
  from Lam.prems obtain B C' C E0 where E: "E = \<lbrace>x : C\<rbrace> E0" and A: "A = B \<rightarrow> C'"
    and M: "\<lbrace>x : B\<rbrace> E0 \<turnstile> M : C'" and v: "valid_ext x C E0"
    by (rule typing_LamE)
  have "\<lbrace>x : B\<rbrace> E0 \<turnstile> N : C'" using M by (rule Lam.IH)
  then have "\<lbrace>x : C\<rbrace> E0 \<turnstile> Lam x N : B \<rightarrow> C'" using v by (rule typing.Lam)
  then show ?case unfolding E A .
next
  case (CompL M N L)
  from CompL.prems obtain E1 where L: "E \<turnstile> L : TEnv E1" and M: "E1 \<turnstile> M : A"
    by (rule typing_CompE)
  have "E1 \<turnstile> N : A" using M by (rule CompL.IH)
  with L show ?case by (rule typing.Comp)
next
  case (CompR M N L)
  from CompR.prems obtain E1 where M: "E \<turnstile> M : TEnv E1" and L: "E1 \<turnstile> L : A"
    by (rule typing_CompE)
  have "E \<turnstile> N : TEnv E1" using M by (rule CompR.IH)
  then show ?case using L by (rule typing.Comp)
next
  case (ExtnL M N x L)
  from ExtnL.prems obtain B C E1 where A: "A = TEnv (\<lbrace>x : B\<rbrace> E1)" and M: "E \<turnstile> M : B"
    and L: "E \<turnstile> L : TEnv (\<lbrace>x : C\<rbrace> E1)" and v: "valid_ext x B E1"
    by (rule typing_ExtnE)
  have "E \<turnstile> N : B" using M by (rule ExtnL.IH)
  then show ?case unfolding A using L v by (rule typing.Extn)
next
  case (ExtnR M N L x)
  from ExtnR.prems obtain B C E1 where A: "A = TEnv (\<lbrace>x : B\<rbrace> E1)" and L: "E \<turnstile> L : B"
    and M: "E \<turnstile> M : TEnv (\<lbrace>x : C\<rbrace> E1)" and v: "valid_ext x B E1"
    by (rule typing_ExtnE)
  have "E \<turnstile> N : TEnv (\<lbrace>x : C\<rbrace> E1)" using M by (rule ExtnR.IH)
  with L show ?case unfolding A using v by (rule typing.Extn)
qed

theorem subject_reduction:
  assumes "E \<turnstile> M\<^sub>1 : A" and "M\<^sub>1 \<rightarrow>\<^sub>w\<^sub>r M\<^sub>2"
  shows "E \<turnstile> M\<^sub>2 : A"
  using assms(2,1) by (rule subject_reduction_aux)

lemmas Theorem_2_10 = subject_reduction

text \<open>Consequences: subject reduction for \<open>\<longrightarrow>\<^sub>w\<^sub>r\<^sup>*\<close>, and for \<open>\<longrightarrow>\<^sub>\<sigma>\<close> and \<open>\<longrightarrow>\<^sub>\<beta>\<close> by
  Remark 2.5.1 (\<^verbatim>\<open>PLAN.md\<close>, 3.4).\<close>

corollary subject_reduction_steps:
  assumes "E \<turnstile> M\<^sub>1 : A" and "M\<^sub>1 \<rightarrow>\<^sub>w\<^sub>r\<^sup>* M\<^sub>2"
  shows "E \<turnstile> M\<^sub>2 : A"
  using assms(2,1)
proof (induction rule: rtranclp_induct)
  case base
  then show ?case .
next
  case (step M M')
  from step.IH[OF step.prems] step.hyps(2) show ?case by (rule subject_reduction)
qed

corollary subject_reduction_sig: "E \<turnstile> M\<^sub>1 : A \<Longrightarrow> M\<^sub>1 \<rightarrow>\<^sub>\<sigma> M\<^sub>2 \<Longrightarrow> E \<turnstile> M\<^sub>2 : A"
  using subject_reduction sig_imp_wr by blast

corollary subject_reduction_bet: "E \<turnstile> M\<^sub>1 : A \<Longrightarrow> M\<^sub>1 \<rightarrow>\<^sub>\<beta> M\<^sub>2 \<Longrightarrow> E \<turnstile> M\<^sub>2 : A"
  using subject_reduction bet_imp_wr by blast

end
