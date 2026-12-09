theory Syntax_Directed
  imports Generic_Instance
begin

section \<open>The syntax-directed type system (Section 4.1, part 2)\<close>

text \<open>
  Definitions 19--22 and Lemmas 3--6 of \<^verbatim>\<open>md/4-1-revised2.md\<close> (notes H9--H13, and notes
  G21--G25 of part 1), and Lemma 8 of \<^verbatim>\<open>md/5-3-revised2.md\<close> (note H18, and note G35 of part
  1), whose proof does not use Lemmas 4--7 and which the proof of Lemma 6 needs (note G25).
\<close>

subsection \<open>Basic facts about instances of schemes\<close>

lemma fBex_fmran_iff [simp]: "(\<exists>s|\<in>|fmran m. P s) \<longleftrightarrow> (\<exists>x s. fmlookup m x = Some s \<and> P s)"
  unfolding Bex_def fmlookup_ran_iff by blast

lemma fBall_fmran_iff [simp]: "(\<forall>s|\<in>|fmran m. P s) \<longleftrightarrow> (\<forall>x s. fmlookup m x = Some s \<longrightarrow> P s)"
  unfolding Ball_def fmlookup_ran_iff by blast

text \<open>Updating an instantiation at one bound tail \<open>\<rho>\<close> (by an environment monotype \<open>E\<close> such that
  \<open>[\<rho> := E]\<close> is a type substitution).\<close>

definition inst_upd :: "subst \<Rightarrow> evar \<Rightarrow> envty \<Rightarrow> subst" where
  "inst_upd \<phi> \<rho> E = (fst \<phi>, (snd \<phi>)(\<rho> := E))"

lemma inst_upd_simps [simp]:
  "fst (inst_upd \<phi> \<rho> E) = fst \<phi>" "snd (inst_upd \<phi> \<rho> E) \<rho>' = (if \<rho>' = \<rho> then E else snd \<phi> \<rho>')"
  by (simp_all add: inst_upd_def)

lemma valid_inst_upd:
  assumes "valid_inst \<phi>" and "tail_inst_ok (pvar \<rho>) E"
  shows "valid_inst (inst_upd \<phi> \<rho> E)"
  using assms by (simp add: valid_inst_def tail_inst_ok_def)

lemma sinst_inst_upd: "Inr \<rho> \<notin> Btv \<sigma> \<Longrightarrow> sinst (inst_upd \<phi> \<rho> E) \<sigma> = sinst \<phi> \<sigma>"
proof (rule sinst_cong)
  fix v
  assume "Inr \<rho> \<notin> Btv \<sigma>" and "v \<in> Btv \<sigma>"
  then show "vimg (inst_upd \<phi> \<rho> E) v = vimg \<phi> v"
    by (cases v) auto
qed

text \<open>For a valid scheme, the bindings of the instance of the tail do not hide the bindings of the
  scheme.\<close>

lemma edom_tinst_disj:
  assumes "valid_senv (SE m t)" and "valid_inst \<phi>"
  shows "x |\<in>| fmdom m \<Longrightarrow> x |\<notin>| edom (tinst \<phi> t)"
proof (cases t)
  case (TBnd \<rho>)
  assume x: "x |\<in>| fmdom m"
  have "x |\<in>| pvar \<rho>" using assms(1) x TBnd by auto
  moreover have "edom (snd \<phi> \<rho>) |\<inter>| pvar \<rho> = {||}" using assms(2) by (rule valid_instD)
  ultimately show ?thesis using TBnd by auto
qed simp

lemma erow_sinst_env [simp]: "erow (sinst_env \<phi> (SE m t)) = erow (tinst \<phi> t)"
  and edom_sinst_env [simp]: "edom (sinst_env \<phi> (SE m t)) = fmdom m |\<union>| edom (tinst \<phi> t)"
  by simp_all

lemma elookup_sinst_env:
  assumes "valid_senv (SE m t)" and "valid_inst \<phi>"
  shows "elookup (sinst_env \<phi> (SE m t)) x =
    (case fmlookup m x of Some s \<Rightarrow> Some (sinst \<phi> s) | None \<Rightarrow> elookup (tinst \<phi> t) x)"
proof (cases "fmlookup m x")
  case (Some s)
  then have "x |\<in>| fmdom m" by (rule fmdomI)
  then have "x |\<notin>| edom (tinst \<phi> t)" using edom_tinst_disj[OF assms] by blast
  with Some show ?thesis by simp
next
  case None
  show ?thesis
  proof (cases "x |\<in>| edom (tinst \<phi> t)")
    case True
    with None show ?thesis by simp
  next
    case False
    then have "elookup (tinst \<phi> t) x = None" by (simp add: elookup_None_iff)
    with None False show ?thesis by simp
  qed
qed

text \<open>The free type variables of a valid scheme occur in each instance.\<close>

lemma Ftv_sinst: "valid_sty \<sigma> \<Longrightarrow> valid_inst \<phi> \<Longrightarrow> Ftv \<sigma> \<subseteq> ftv (sinst \<phi> \<sigma>)"
  and Ftv_env_sinst_env: "valid_senv e \<Longrightarrow> valid_inst \<phi> \<Longrightarrow> Ftv_env e \<subseteq> ftv_env (sinst_env \<phi> e)"
proof (induction \<sigma> and e)
  case (SE m t)
  show ?case
  proof
    fix v
    assume "v \<in> Ftv_env (SE m t)"
    then consider "v \<in> stail_ftv t" | x s where "fmlookup m x = Some s" "v \<in> Ftv s"
      by (auto simp: Ftv_env_iff)
    then show "v \<in> ftv_env (sinst_env \<phi> (SE m t))"
    proof cases
      case 1
      then obtain \<rho> where "t = TFree \<rho>" "v = Inr \<rho>" by (cases t) auto
      then show ?thesis by simp
    next
      case (2 x s)
      have s: "s \<in> fmran' m" using 2(1) by (rule fmran'I)
      have "valid_sty s" using SE.prems(1) 2(1) by auto
      then have "v \<in> ftv (sinst \<phi> s)" using SE.IH[OF s] SE.prems(2) 2(2) by blast
      moreover have "elookup (sinst_env \<phi> (SE m t)) x = Some (sinst \<phi> s)"
        using elookup_sinst_env[OF SE.prems] 2(1) by simp
      ultimately show ?thesis using ftv_elookup_subset by blast
    qed
  qed
qed auto

text \<open>A more general valid outermost-quantified environment type has fewer free type variables,
  also of environment type variables (note H11): a free variable of \<open>e'\<close> occurs in every
  instance of \<open>e'\<close>, and an instance of \<open>e\<close> built from fresh variables has no other free
  variables than those of \<open>e\<close>.\<close>

lemma gen_inst_env_Ftv:
  assumes le: "e' \<preceq>\<^sub>e e" and v': "valid_senv e'"
  shows "Ftv_env e' \<subseteq> Ftv_env e"
proof
  fix v
  assume v: "v \<in> Ftv_env e'"
  define Y where "Y = insert v (Ftv_env e)"
  have finY: "finite Y" by (simp add: Y_def)
  define a where "a i = fresh_tvar {\<alpha>. Inl \<alpha> \<in> Y} i" for i
  define b where "b = fresh_ev {\<rho>. Inr \<rho> \<in> Y} 0"
  have aY: "Inl (a i) \<notin> Y" for i
    using fresh_tvar_notin[of "{\<alpha>. Inl \<alpha> \<in> Y}" i] finY by (simp add: a_def)
  have bY: "Inr (b \<rho>) \<notin> Y" for \<rho>
    using fresh_ev_notin[of "{\<rho>. Inr \<rho> \<in> Y}" 0 \<rho>] finY by (simp add: b_def)
  let ?\<phi> = "(\<lambda>i. TVar (a i), \<lambda>\<rho>. Env fmempty (b \<rho>))"
  have v\<phi>: "valid_inst ?\<phi>" by (simp add: valid_inst_def b_def)
  have "sinst_env ?\<phi> e \<in> sinsts_env e" using v\<phi> by (rule sinst_env_in_sinsts_env)
  with le have "sinst_env ?\<phi> e \<in> sinsts_env e'" by (auto simp: gen_inst_env_iff)
  then obtain \<phi>' where \<phi>': "valid_inst \<phi>'" and eq: "sinst_env ?\<phi> e = sinst_env \<phi>' e'"
    unfolding sinsts_env_def by blast
  have "v \<in> ftv_env (sinst_env \<phi>' e')" using Ftv_env_sinst_env[OF v' \<phi>'] v by blast
  then have "v \<in> ftv_env (sinst_env ?\<phi> e)" using eq by simp
  then have "v \<in> Ftv_env e \<union> (\<Union>u \<in> Btv_env e. ftv (vimg ?\<phi> u))"
    using ftv_env_sinst_env_subset by blast
  moreover have "v \<notin> ftv (vimg ?\<phi> u)" for u
  proof (cases u)
    case (Inl i)
    then show ?thesis using aY[of i] by (auto simp: Y_def)
  next
    case (Inr \<rho>)
    then show ?thesis using bY[of \<rho>] by (auto simp: Y_def)
  qed
  ultimately show "v \<in> Ftv_env e" by blast
qed

subsection \<open>Definition 19: the closure\<close>

text \<open>\<open>closure H F\<close> is \<open>\<forall>(H, \<E>)\<close> for \<open>F = Ftv(\<E>)\<close> (note H9): the variables of both kinds of the
  environment monotype \<open>H\<close> that are not in \<open>F\<close> and occur in exactly one place of \<open>H\<close> are
  quantified (\<open>one_place\<close>).  The places of \<open>H\<close> are the types of its bindings and its tail.  The
  first argument is an environment monotype, as in all uses in the paper.  A quantified
  variable is named by itself (\<open>sgen\<close>).\<close>

definition one_place :: "envty \<Rightarrow> tvar + evar \<Rightarrow> bool" where
  "one_place H v \<longleftrightarrow> (if v = Inr (erow H) then (\<forall>x A. elookup H x = Some A \<longrightarrow> v \<notin> ftv A)
     else (\<exists>!x. \<exists>A. elookup H x = Some A \<and> v \<in> ftv A))"

definition clos_vars :: "envty \<Rightarrow> (tvar + evar) set \<Rightarrow> (tvar + evar) set" where
  "clos_vars H F = {v. v \<notin> F \<and> one_place H v}"

definition closure :: "envty \<Rightarrow> (tvar + evar) set \<Rightarrow> senv" where
  "closure H F = sgen_env (clos_vars H F) (smono_env H)"

lemmas Definition_19 = one_place_def clos_vars_def closure_def

lemma clos_vars_mono: "F' \<subseteq> F \<Longrightarrow> clos_vars H F \<subseteq> clos_vars H F'"
  by (auto simp: clos_vars_def)

lemma clos_vars_ftv: "v \<in> clos_vars H F \<Longrightarrow> v \<in> ftv_env H"
proof -
  assume v: "v \<in> clos_vars H F"
  show "v \<in> ftv_env H"
  proof (cases "v = Inr (erow H)")
    case True
    then show ?thesis by (cases H) simp
  next
    case False
    with v obtain x A where "elookup H x = Some A" "v \<in> ftv A"
      by (auto simp: clos_vars_def one_place_def)
    then show ?thesis using ftv_elookup_subset by blast
  qed
qed

lemma finite_clos_vars [simp]: "finite (clos_vars H F)"
proof (rule finite_subset)
  show "clos_vars H F \<subseteq> ftv_env H" using clos_vars_ftv by blast
  show "finite (ftv_env H)" using finite_Ftv_env[of "smono_env H"] by simp
qed

lemma closure_SE:
  "closure H F = SE (fmmap (sgen (clos_vars H F)) (fmmap smono (ebinds H)))
     (if Inr (erow H) \<in> clos_vars H F then TBnd (erow H) else TFree (erow H))"
  by (cases H) (simp add: closure_def gen_emap_def)

lemma valid_closure [simp]: "valid_senv (closure H F) \<longleftrightarrow> valid_env H"
  unfolding closure_def by (simp add: valid_sclose_map_env)

lemma Btv_sgen_smono: "Btv (sgen S (smono A)) = S \<inter> ftv A"
proof -
  have "cl_name (gen_tmap S) (gen_emap S) v = (if v \<in> S then Some v else None)" for v
    by (cases v) (simp_all add: gen_tmap_def gen_emap_def)
  then show ?thesis by (auto simp: Btv_sclose_map split: if_splits)
qed

lemma tail_only_closure: "tail_only (closure H F)"
proof (cases "Inr (erow H) \<in> clos_vars H F")
  case True
  then have none: "Inr (erow H) \<notin> ftv A" if "elookup H x = Some A" for x A
    using that by (auto simp: clos_vars_def one_place_def)
  show ?thesis
    unfolding closure_SE using True
    by (auto simp: tail_only_TBnd Btv_sgen_smono dest: none)
next
  case False
  then show ?thesis unfolding closure_SE by simp
qed

lemma Ftv_closure: "Ftv_env (closure H F) = ftv_env H - clos_vars H F"
proof -
  have "Ftv_env (closure H F) = Ftv_env (smono_env H) - Inl ` {\<alpha>. Inl \<alpha> \<in> clos_vars H F} -
      Inr ` {\<rho>. Inr \<rho> \<in> clos_vars H F}"
    by (simp add: closure_def)
  also have "\<dots> = ftv_env H - clos_vars H F"
  proof -
    have "Inl ` {\<alpha>. Inl \<alpha> \<in> S} \<union> Inr ` {\<rho>. Inr \<rho> \<in> S} = S" for S :: "(tvar + evar) set"
    proof
      show "S \<subseteq> Inl ` {\<alpha>. Inl \<alpha> \<in> S} \<union> Inr ` {\<rho>. Inr \<rho> \<in> S}"
      proof
        fix v assume "v \<in> S"
        then show "v \<in> Inl ` {\<alpha>. Inl \<alpha> \<in> S} \<union> Inr ` {\<rho>. Inr \<rho> \<in> S}" by (cases v) auto
      qed
    qed auto
    then show ?thesis by (simp only: Ftv_env_smono) blast
  qed
  finally show ?thesis .
qed

text \<open>The instances of the closure are the substitution instances of \<open>H\<close> on the quantified
  variables.\<close>

lemma sinst_env_closure: "sinst_env \<phi> (closure H F) = esubst (srestrict \<phi> (clos_vars H F)) H"
  unfolding closure_def by (rule sinst_env_sgen)

lemma valid_inst_srestrict: "valid_inst \<phi> \<Longrightarrow> valid_inst (srestrict \<phi> S)"
  unfolding valid_inst_def srestrict_def by auto

lemma srestrict_srestrict_sub: "S \<subseteq> S' \<Longrightarrow> srestrict (srestrict \<phi> S) S' = srestrict \<phi> S"
  by (auto simp: srestrict_def fun_eq_iff)

text \<open>More quantified variables give more instances: the closure with fewer avoided variables
  is more general.\<close>

lemma closure_gen_inst_mono:
  assumes "F' \<subseteq> F"
  shows "closure H F' \<preceq>\<^sub>e closure H F"
  unfolding gen_inst_env_iff
proof
  fix E
  assume "E \<in> sinsts_env (closure H F)"
  then obtain \<phi> where \<phi>: "valid_inst \<phi>" and E: "E = sinst_env \<phi> (closure H F)"
    unfolding sinsts_env_def by blast
  let ?\<psi> = "srestrict \<phi> (clos_vars H F)"
  have "E = sinst_env ?\<psi> (closure H F')"
    using E srestrict_srestrict_sub[OF clos_vars_mono[OF assms], of \<phi> H]
    by (simp add: sinst_env_closure)
  moreover have "valid_inst ?\<psi>" using \<phi> by (rule valid_inst_srestrict)
  ultimately show "E \<in> sinsts_env (closure H F')"
    unfolding sinsts_env_def by blast
qed

subsection \<open>Definition 20: the syntax-directed type system\<close>

text \<open>\<open>\<epsilon> \<triangleright> M : A\<close> has an outermost-quantified environment type \<open>\<epsilon>\<close> (a scheme \<open>SE m t\<close>) and a
  general monotype \<open>A\<close> (note G22 for the symbol).  As note H10 says:
  \<^item> In rules Var and Id, an instance of \<open>\<epsilon>\<close> by a valid instantiation is taken; rule Var looks
    the variable up in the instance, so a variable that belongs to a quantified tail gets
    every type.
  \<^item> Rule Lam has two forms.  In the first, the context binds \<open>x\<close>; the premise has the
    monotype \<open>A\<close> without bound variables (the side condition \<open>\<alpha>\<^sub>1, \<dots>, \<alpha>\<^sub>n \<notin> Ftv(A)\<close>), and the
    scheme \<open>c\<close> of \<open>x\<close> in the conclusion is any well-formed scheme.  In the second (\<open>LamU\<close>), the
    quantified tail \<open>\<rho>\<close> of the context neither binds nor prohibits \<open>x\<close>, and it is unfolded to
    \<open>{x : A}\<rho>'\<close> with a bound tail \<open>\<rho>'\<close> that is new (not bound in the context) and has
    \<open>PVar(\<rho>') = PVar(\<rho>) \<union> {x}\<close>.  Since a quantified tail does not occur in the bindings
    (Definition 17), the bindings are kept.
  \<^item> Rule Comp has the closure of Definition 19 (note H9).
  The context of rules Var, Id and Lam is well formed (note G22) and satisfies the condition of
  Definition 17; so do all contexts of derivable judgements, and their types are well formed
  (\<open>sdtyping_valid\<close>).\<close>

inductive sdtyping :: "senv \<Rightarrow> trm \<Rightarrow> ty \<Rightarrow> bool"  ("_ \<triangleright> _ : _" [51, 51, 51] 50) where
  Var: "valid_senv \<epsilon> \<Longrightarrow> tail_only \<epsilon> \<Longrightarrow> valid_inst \<phi> \<Longrightarrow> elookup (sinst_env \<phi> \<epsilon>) x = Some A \<Longrightarrow>
    \<epsilon> \<triangleright> Var x : A"
| Lam: "SE (fmupd x (smono A) m) t \<triangleright> M : B \<Longrightarrow> valid_sty c \<Longrightarrow> tail_only (SE (fmupd x c m) t) \<Longrightarrow>
    SE (fmupd x c m) t \<triangleright> Lam x M : A \<rightarrow> B"
| LamU: "SE (fmupd x (smono A) m) (TBnd \<rho>') \<triangleright> M : B \<Longrightarrow> x |\<notin>| fmdom m \<Longrightarrow> x |\<notin>| pvar \<rho> \<Longrightarrow>
    pvar \<rho>' = finsert x (pvar \<rho>) \<Longrightarrow> Inr \<rho>' \<notin> Btv_env (SE m (TBnd \<rho>)) \<Longrightarrow>
    tail_only (SE m (TBnd \<rho>)) \<Longrightarrow> SE m (TBnd \<rho>) \<triangleright> Lam x M : A \<rightarrow> B"
| App: "\<epsilon> \<triangleright> M : A \<rightarrow> B \<Longrightarrow> \<epsilon> \<triangleright> N : A \<Longrightarrow> \<epsilon> \<triangleright> App M N : B"
| Id: "valid_senv \<epsilon> \<Longrightarrow> tail_only \<epsilon> \<Longrightarrow> valid_inst \<phi> \<Longrightarrow> \<epsilon> \<triangleright> Id : TEnv (sinst_env \<phi> \<epsilon>)"
| Comp: "\<epsilon> \<triangleright> N : TEnv H \<Longrightarrow> closure H (Ftv_env \<epsilon>) \<triangleright> M : A \<Longrightarrow> \<epsilon> \<triangleright> Comp M N : A"
| Extn: "\<epsilon> \<triangleright> M : A \<Longrightarrow> \<epsilon> \<triangleright> N : TEnv (\<lbrace>x : C\<rbrace> H) \<Longrightarrow> x |\<notin>| edom H \<Longrightarrow>
    \<epsilon> \<triangleright> Extn M x N : TEnv (\<lbrace>x : A\<rbrace> H)"

lemmas Definition_20 = sdtyping.intros

lemma sdtyping_valid: "\<epsilon> \<triangleright> M : A \<Longrightarrow> valid_senv \<epsilon> \<and> tail_only \<epsilon> \<and> valid_ty A"
proof (induction rule: sdtyping.induct)
  case (Var \<epsilon> \<phi> x A)
  have "valid_env (sinst_env \<phi> \<epsilon>)" using Var.hyps(1,3) by (rule valid_sinst_env)
  then have "valid_ty A" using Var.hyps(4) by (rule valid_ty_elookup)
  with Var.hyps show ?case by simp
next
  case (Lam x A m t M B c)
  then show ?case by (auto split: if_splits)
next
  case (LamU x A m \<rho>' M B \<rho>)
  have vp: "valid_senv (SE (fmupd x (smono A) m) (TBnd \<rho>'))" and vB: "valid_ty B"
    using LamU.IH by simp_all
  then have dom: "finsert x (fmdom m) |\<subseteq>| finsert x (pvar \<rho>)"
    and vm: "\<And>y s. fmlookup (fmupd x (smono A) m) y = Some s \<Longrightarrow> valid_sty s"
    using LamU.hyps(4) by auto
  have "fmdom m |\<subseteq>| pvar \<rho>" using dom LamU.hyps(2) by auto
  moreover have "valid_sty s" if "fmlookup m y = Some s" for y s
  proof -
    have "y \<noteq> x" using that LamU.hyps(2) by (auto dest: fmdomI)
    with that show ?thesis using vm[of y s] by simp
  qed
  moreover have "valid_ty A" using vm[of x "smono A"] by simp
  ultimately show ?case using LamU.hyps(6) vB by simp
next
  case (Id \<epsilon> \<phi>)
  then show ?case by (simp add: valid_sinst_env)
next
  case (Extn \<epsilon> M A N x C H)
  then show ?case by (simp add: valid_env_ext)
qed auto

subsection \<open>Lemma 3\<close>

text \<open>The proof is by induction on the derivation.  For rule Comp it uses that a more general
  context has fewer free type variables, so that its closure quantifies more variables (notes
  G22 and H11).  For rule Lam it uses that the instances of the premise context of either form
  are the instances of the context that bind \<open>x\<close>, with the type of \<open>x\<close> replaced by \<open>A\<close>
  (\<open>upd_insts\<close>, note H11); this description is monotone in the set of instances.  The more
  general context \<open>\<epsilon>'\<close> is well formed and satisfies the condition of Definition 17, as all
  contexts in the rules.\<close>

definition upd_insts :: "var \<Rightarrow> ty \<Rightarrow> envty set \<Rightarrow> envty set" where
  "upd_insts x A S = {\<lbrace>x : A\<rbrace> env_drop x E |E. E \<in> S \<and> x |\<in>| edom E}"

lemma upd_insts_mono: "S \<subseteq> S' \<Longrightarrow> upd_insts x A S \<subseteq> upd_insts x A S'"
  by (auto simp: upd_insts_def)

text \<open>The first form of rule Lam: the context binds \<open>x\<close>.\<close>

lemma sinst_env_upd:
  assumes v: "valid_senv (SE (fmupd x c m) t)" and \<phi>: "valid_inst \<phi>"
  shows "sinst_env \<phi> (SE (fmupd x (smono A) m) t) = \<lbrace>x : A\<rbrace> env_drop x (sinst_env \<phi> (SE (fmupd x c m) t))"
proof (rule env_eqI)
  have x: "x |\<notin>| edom (tinst \<phi> t)" using edom_tinst_disj[OF v \<phi>] by simp
  show "erow (sinst_env \<phi> (SE (fmupd x (smono A) m) t)) =
      erow (\<lbrace>x : A\<rbrace> env_drop x (sinst_env \<phi> (SE (fmupd x c m) t)))"
    by simp
  fix y
  show "elookup (sinst_env \<phi> (SE (fmupd x (smono A) m) t)) y =
      elookup (\<lbrace>x : A\<rbrace> env_drop x (sinst_env \<phi> (SE (fmupd x c m) t))) y"
    using x by (auto simp: fmdom_notD elookup_None_iff)
qed

lemma sinsts_env_Lam:
  assumes v: "valid_senv (SE (fmupd x c m) t)"
  shows "sinsts_env (SE (fmupd x (smono A) m) t) = upd_insts x A (sinsts_env (SE (fmupd x c m) t))"
proof
  show "sinsts_env (SE (fmupd x (smono A) m) t) \<subseteq> upd_insts x A (sinsts_env (SE (fmupd x c m) t))"
  proof
    fix E
    assume "E \<in> sinsts_env (SE (fmupd x (smono A) m) t)"
    then obtain \<phi> where \<phi>: "valid_inst \<phi>" and E: "E = sinst_env \<phi> (SE (fmupd x (smono A) m) t)"
      unfolding sinsts_env_def by blast
    have "E = \<lbrace>x : A\<rbrace> env_drop x (sinst_env \<phi> (SE (fmupd x c m) t))"
      using E sinst_env_upd[OF v \<phi>] by simp
    moreover have "sinst_env \<phi> (SE (fmupd x c m) t) \<in> sinsts_env (SE (fmupd x c m) t)"
      using \<phi> by (rule sinst_env_in_sinsts_env)
    moreover have "x |\<in>| edom (sinst_env \<phi> (SE (fmupd x c m) t))" by simp
    ultimately show "E \<in> upd_insts x A (sinsts_env (SE (fmupd x c m) t))"
      unfolding upd_insts_def by blast
  qed
  show "upd_insts x A (sinsts_env (SE (fmupd x c m) t)) \<subseteq> sinsts_env (SE (fmupd x (smono A) m) t)"
  proof
    fix E
    assume "E \<in> upd_insts x A (sinsts_env (SE (fmupd x c m) t))"
    then obtain \<phi> where \<phi>: "valid_inst \<phi>" and E: "E = \<lbrace>x : A\<rbrace> env_drop x (sinst_env \<phi> (SE (fmupd x c m) t))"
      unfolding upd_insts_def sinsts_env_def by blast
    have "E = sinst_env \<phi> (SE (fmupd x (smono A) m) t)"
      using E sinst_env_upd[OF v \<phi>] by simp
    with \<phi> show "E \<in> sinsts_env (SE (fmupd x (smono A) m) t)"
      unfolding sinsts_env_def by blast
  qed
qed

text \<open>The second form of rule Lam: the quantified tail \<open>\<rho>\<close> is unfolded to \<open>{x : A}\<rho>'\<close>.  The
  new tail \<open>\<rho>'\<close> is not bound in the context, and the old one \<open>\<rho>\<close> does not occur in the
  bindings (Definition 17), so the bindings have the same instances.\<close>

lemma elookup_add_ebinds:
  "elookup (Env (M ++\<^sub>f ebinds F) (erow F)) y = (if y |\<in>| edom F then elookup F y else fmlookup M y)"
  by simp

lemma sinsts_env_LamU:
  assumes v: "valid_senv (SE m (TBnd \<rho>))" and to: "tail_only (SE m (TBnd \<rho>))"
    and xm: "x |\<notin>| fmdom m" and x\<rho>: "x |\<notin>| pvar \<rho>" and p: "pvar \<rho>' = finsert x (pvar \<rho>)"
    and new: "Inr \<rho>' \<notin> Btv_env (SE m (TBnd \<rho>))" and vA: "valid_ty A"
  shows "sinsts_env (SE (fmupd x (smono A) m) (TBnd \<rho>')) = upd_insts x A (sinsts_env (SE m (TBnd \<rho>)))"
proof
  have dm: "fmdom m |\<subseteq>| pvar \<rho>" using v by simp
  have no\<rho>: "Inr \<rho> \<notin> Btv s" if "fmlookup m y = Some s" for y s
    using to that by (simp add: tail_only_TBnd)
  have no\<rho>': "Inr \<rho>' \<notin> Btv s" if "fmlookup m y = Some s" for y s
    using new that unfolding Btv_env_iff by blast
  have mm: "fmmap (sinst (inst_upd \<phi> \<rho>'' G)) m = fmmap (sinst \<phi>) m"
    if "\<rho>'' = \<rho> \<or> \<rho>'' = \<rho>'" for \<phi> \<rho>'' G
  proof (rule fmap.map_cong0)
    fix s
    assume "s \<in> fmran' m"
    then obtain y where "fmlookup m y = Some s" by (auto simp: fmlookup_ran'_iff)
    then have "Inr \<rho>'' \<notin> Btv s" using that no\<rho> no\<rho>' by blast
    then show "sinst (inst_upd \<phi> \<rho>'' G) s = sinst \<phi> s" by (rule sinst_inst_upd)
  qed
  have \<rho>\<rho>': "\<rho>' \<noteq> \<rho>" using p x\<rho> by auto
  show "sinsts_env (SE (fmupd x (smono A) m) (TBnd \<rho>')) \<subseteq> upd_insts x A (sinsts_env (SE m (TBnd \<rho>)))"
  proof
    fix E
    assume "E \<in> sinsts_env (SE (fmupd x (smono A) m) (TBnd \<rho>'))"
    then obtain \<phi> where \<phi>: "valid_inst \<phi>" and E: "E = sinst_env \<phi> (SE (fmupd x (smono A) m) (TBnd \<rho>'))"
      unfolding sinsts_env_def by blast
    let ?E' = "snd \<phi> \<rho>'"
    have vE': "valid_env ?E'" and d': "edom ?E' |\<inter>| pvar \<rho>' = {||}" and p': "pvar \<rho>' |\<subseteq>| pvar (erow ?E')"
      using \<phi> by (simp_all add: valid_instD)
    have xE': "x |\<notin>| edom ?E'" using d' p by auto
    have xrow: "x |\<in>| pvar (erow ?E')" using p' p by auto
    let ?F = "\<lbrace>x : A\<rbrace> ?E'"
    have tF: "tail_inst_ok (pvar \<rho>) ?F"
      unfolding tail_inst_ok_def
    proof (intro conjI)
      show "valid_env ?F" using xE' xrow vA vE' by (simp add: valid_env_ext)
      show "edom ?F |\<inter>| pvar \<rho> = {||}" using x\<rho> d' p by auto
      show "pvar \<rho> |\<subseteq>| pvar (erow ?F)" using p' p by auto
    qed
    let ?\<phi>0 = "inst_upd \<phi> \<rho> ?F"
    have v0: "valid_inst ?\<phi>0" using \<phi> tF by (rule valid_inst_upd)
    let ?I = "sinst_env ?\<phi>0 (SE m (TBnd \<rho>))"
    have I: "?I = Env (fmmap (sinst \<phi>) m ++\<^sub>f ebinds ?F) (erow ?F)"
      using mm[of \<rho> \<phi> ?F] by simp
    have "E = \<lbrace>x : A\<rbrace> env_drop x ?I"
    proof (rule env_eqI)
      show "erow E = erow (\<lbrace>x : A\<rbrace> env_drop x ?I)" using E I \<rho>\<rho>' by simp
      fix y
      have Ey: "elookup E y = (if y |\<in>| edom ?E' then elookup ?E' y else fmlookup (fmupd x A (fmmap (sinst \<phi>) m)) y)"
        using E \<rho>\<rho>' by (simp add: fmmap_fmupd)
      show "elookup E y = elookup (\<lbrace>x : A\<rbrace> env_drop x ?I) y"
        unfolding Ey I using xE' by auto
    qed
    moreover have "?I \<in> sinsts_env (SE m (TBnd \<rho>))" using v0 by (rule sinst_env_in_sinsts_env)
    moreover have "x |\<in>| edom ?I" using I by simp
    ultimately show "E \<in> upd_insts x A (sinsts_env (SE m (TBnd \<rho>)))"
      unfolding upd_insts_def by blast
  qed
  show "upd_insts x A (sinsts_env (SE m (TBnd \<rho>))) \<subseteq> sinsts_env (SE (fmupd x (smono A) m) (TBnd \<rho>'))"
  proof
    fix E
    assume "E \<in> upd_insts x A (sinsts_env (SE m (TBnd \<rho>)))"
    then obtain \<phi> where \<phi>: "valid_inst \<phi>" and E: "E = \<lbrace>x : A\<rbrace> env_drop x (sinst_env \<phi> (SE m (TBnd \<rho>)))"
      and xin: "x |\<in>| edom (sinst_env \<phi> (SE m (TBnd \<rho>)))"
      unfolding upd_insts_def sinsts_env_def by blast
    let ?E = "snd \<phi> \<rho>"
    have vE: "valid_env ?E" and d: "edom ?E |\<inter>| pvar \<rho> = {||}" and pr: "pvar \<rho> |\<subseteq>| pvar (erow ?E)"
      using \<phi> by (simp_all add: valid_instD)
    have xE: "x |\<in>| edom ?E" using xin xm by simp
    let ?G = "env_drop x ?E"
    have tG: "tail_inst_ok (pvar \<rho>') ?G"
      unfolding tail_inst_ok_def
    proof (intro conjI)
      show "valid_env ?G" using vE by (rule valid_env_drop)
      show "edom ?G |\<inter>| pvar \<rho>' = {||}" using d p by auto
      have "x |\<in>| pvar (erow ?E)" using xE valid_env_edom_pvar[OF vE] by blast
      then show "pvar \<rho>' |\<subseteq>| pvar (erow ?G)" using pr p by auto
    qed
    let ?\<phi>1 = "inst_upd \<phi> \<rho>' ?G"
    have v1: "valid_inst ?\<phi>1" using \<phi> tG by (rule valid_inst_upd)
    have "E = sinst_env ?\<phi>1 (SE (fmupd x (smono A) m) (TBnd \<rho>'))"
    proof (rule env_eqI)
      show "erow E = erow (sinst_env ?\<phi>1 (SE (fmupd x (smono A) m) (TBnd \<rho>')))" using E by simp
      fix y
      have r: "sinst_env ?\<phi>1 (SE (fmupd x (smono A) m) (TBnd \<rho>')) =
          Env (fmupd x A (fmmap (sinst \<phi>) m) ++\<^sub>f ebinds ?G) (erow ?G)"
        using mm[of \<rho>' \<phi> ?G] by (simp add: fmmap_fmupd)
      show "elookup E y = elookup (sinst_env ?\<phi>1 (SE (fmupd x (smono A) m) (TBnd \<rho>'))) y"
        unfolding r E using xm by (auto simp: fmdom_notD)
    qed
    with v1 show "E \<in> sinsts_env (SE (fmupd x (smono A) m) (TBnd \<rho>'))"
      unfolding sinsts_env_def by blast
  qed
qed

lemma valid_senv_lookup: "valid_senv (SE m t) \<Longrightarrow> fmlookup m x = Some s \<Longrightarrow> valid_sty s"
  by auto

lemma tail_only_upd_fresh:
  assumes "Inr \<rho>' \<notin> Btv_env (SE m t)"
  shows "tail_only (SE (fmupd x (smono A) m) (TBnd \<rho>'))"
  unfolding tail_only_TBnd
proof (intro allI impI)
  fix y s
  assume "fmlookup (fmupd x (smono A) m) y = Some s"
  then show "Inr \<rho>' \<notin> Btv s"
  proof (cases "y = x")
    case False
    with \<open>fmlookup (fmupd x (smono A) m) y = Some s\<close> have "fmlookup m y = Some s" by simp
    then show ?thesis using assms unfolding Btv_env_iff by blast
  qed auto
qed

text \<open>A context that is more general than one with an instance binding \<open>x\<close> binds \<open>x\<close> or has a
  quantified tail that neither binds nor prohibits \<open>x\<close>.\<close>

lemma binds_or_tail:
  assumes "E \<in> sinsts_env (SE m t)" and "x |\<in>| edom E" and "x |\<notin>| fmdom m"
  obtains \<rho> where "t = TBnd \<rho>" and "x |\<notin>| pvar \<rho>"
proof -
  from assms(1) obtain \<phi> where \<phi>: "valid_inst \<phi>" and E: "E = sinst_env \<phi> (SE m t)"
    unfolding sinsts_env_def by blast
  have "x |\<in>| edom (tinst \<phi> t)" using assms(2,3) E by simp
  then obtain \<rho> where t: "t = TBnd \<rho>" and x: "x |\<in>| edom (snd \<phi> \<rho>)" by (cases t) auto
  have "edom (snd \<phi> \<rho>) |\<inter>| pvar \<rho> = {||}" using \<phi> by (rule valid_instD)
  with x have "x |\<notin>| pvar \<rho>" by auto
  with t show ?thesis by (rule that)
qed

text \<open>An instance of a context with a quantified tail that binds \<open>x\<close>.\<close>

lemma sinsts_env_bind_x:
  assumes "x |\<notin>| pvar \<rho>"
  obtains E where "E \<in> sinsts_env (SE m (TBnd \<rho>))" and "x |\<in>| edom E"
proof -
  obtain \<rho>1 where \<rho>1: "pvar \<rho>1 = finsert x (pvar \<rho>)"
    using pvar_inverse_infinite infinite_imp_nonempty by blast
  let ?F = "\<lbrace>x : TVar 0\<rbrace> Env fmempty \<rho>1"
  have "tail_inst_ok (pvar \<rho>) ?F" using assms \<rho>1 by (auto simp: tail_inst_ok_def)
  then have v: "valid_inst (inst_upd id_subst \<rho> ?F)" by (rule valid_inst_upd[OF valid_inst_id])
  let ?E = "sinst_env (inst_upd id_subst \<rho> ?F) (SE m (TBnd \<rho>))"
  have "?E \<in> sinsts_env (SE m (TBnd \<rho>))" using v by (rule sinst_env_in_sinsts_env)
  moreover have "x |\<in>| edom ?E" by simp
  ultimately show ?thesis by (rule that)
qed

lemma gen_inst_env_inst:
  assumes "e' \<preceq>\<^sub>e e" and "E \<in> sinsts_env e"
  shows "E \<in> sinsts_env e'"
  using assms by (auto simp: gen_inst_env_iff)

theorem Lemma_3:
  "\<epsilon> \<triangleright> M : A \<Longrightarrow> \<epsilon>' \<preceq>\<^sub>e \<epsilon> \<Longrightarrow> valid_senv \<epsilon>' \<Longrightarrow> tail_only \<epsilon>' \<Longrightarrow> \<epsilon>' \<triangleright> M : A"
proof (induction arbitrary: \<epsilon>' rule: sdtyping.induct)
  case (Var \<epsilon> \<phi> x A)
  have "sinst_env \<phi> \<epsilon> \<in> sinsts_env \<epsilon>'"
    using Var.prems(1) sinst_env_in_sinsts_env[OF Var.hyps(3)] by (rule gen_inst_env_inst)
  then obtain \<phi>' where \<phi>': "valid_inst \<phi>'" and eq: "sinst_env \<phi> \<epsilon> = sinst_env \<phi>' \<epsilon>'"
    unfolding sinsts_env_def by blast
  show ?case using Var.prems(2,3) \<phi>' Var.hyps(4)[unfolded eq] by (rule sdtyping.Var)
next
  case (Id \<epsilon> \<phi>)
  have "sinst_env \<phi> \<epsilon> \<in> sinsts_env \<epsilon>'"
    using Id.prems(1) sinst_env_in_sinsts_env[OF Id.hyps(3)] by (rule gen_inst_env_inst)
  then obtain \<phi>' where \<phi>': "valid_inst \<phi>'" and eq: "sinst_env \<phi> \<epsilon> = sinst_env \<phi>' \<epsilon>'"
    unfolding sinsts_env_def by blast
  have "\<epsilon>' \<triangleright> Id : TEnv (sinst_env \<phi>' \<epsilon>')" using Id.prems(2,3) \<phi>' by (rule sdtyping.Id)
  with eq show ?case by simp
next
  case (App \<epsilon> M A B N)
  then show ?case by (blast intro: sdtyping.App)
next
  case (Extn \<epsilon> M A N x C H)
  then show ?case by (blast intro: sdtyping.Extn)
next
  case (Comp \<epsilon> N H M A)
  have N: "\<epsilon>' \<triangleright> N : TEnv H" using Comp.prems by (rule Comp.IH(1))
  have vH: "valid_env H" using sdtyping_valid[OF Comp.hyps(1)] by simp
  have "closure H (Ftv_env \<epsilon>') \<triangleright> M : A"
  proof (rule Comp.IH(2))
    show "closure H (Ftv_env \<epsilon>') \<preceq>\<^sub>e closure H (Ftv_env \<epsilon>)"
      using gen_inst_env_Ftv[OF Comp.prems(1,2)] by (rule closure_gen_inst_mono)
    show "valid_senv (closure H (Ftv_env \<epsilon>'))" using vH by simp
    show "tail_only (closure H (Ftv_env \<epsilon>'))" by (rule tail_only_closure)
  qed
  with N show ?case by (rule sdtyping.Comp)
next
  case (Lam x A m t M B c)
  have vP: "valid_senv (SE (fmupd x (smono A) m) t)"
    using sdtyping_valid[OF Lam.hyps(1)] by simp
  have vA: "valid_ty A" using valid_senv_lookup[OF vP, of x "smono A"] by simp
  have v\<epsilon>: "valid_senv (SE (fmupd x c m) t)" using vP Lam.hyps(2) by (auto split: if_splits)
  have inst_P: "sinsts_env (SE (fmupd x (smono A) m) t) = upd_insts x A (sinsts_env (SE (fmupd x c m) t))"
    using v\<epsilon> by (rule sinsts_env_Lam)
  have sub: "sinsts_env (SE (fmupd x c m) t) \<subseteq> sinsts_env \<epsilon>'"
    using Lam.prems(1) by (simp add: gen_inst_env_iff)
  obtain m' t' where \<epsilon>': "\<epsilon>' = SE m' t'" by (cases \<epsilon>')
  obtain E0 where E0: "E0 \<in> sinsts_env (SE (fmupd x c m) t)"
    using sinsts_env_nonempty by blast
  have xE0: "x |\<in>| edom E0" using E0 by (auto simp: sinsts_env_def)
  show ?case
  proof (cases "x |\<in>| fmdom m'")
    case True
    then obtain c' where c': "fmlookup m' x = Some c'" by (auto simp: fmlookup_dom_iff)
    have m': "fmupd x c' m' = m'" using c' by (intro fmap_ext) auto
    have v': "valid_senv (SE (fmupd x c' m') t')" using Lam.prems(2) \<epsilon>' m' by simp
    have P': "sinsts_env (SE (fmupd x (smono A) m') t') = upd_insts x A (sinsts_env (SE (fmupd x c' m') t'))"
      using v' by (rule sinsts_env_Lam)
    have "SE (fmupd x (smono A) m') t' \<triangleright> M : B"
    proof (rule Lam.IH)
      show "SE (fmupd x (smono A) m') t' \<preceq>\<^sub>e SE (fmupd x (smono A) m) t"
        unfolding gen_inst_env_iff inst_P P' using sub \<epsilon>' m' by (simp add: upd_insts_mono)
      show "valid_senv (SE (fmupd x (smono A) m') t')" using v' vA by (auto split: if_splits)
      have "tail_only (SE (fmupd x c' m') t')" using Lam.prems(3) \<epsilon>' m' by simp
      then show "tail_only (SE (fmupd x (smono A) m') t')"
        by (cases t') (auto simp: tail_only_TBnd split: if_splits)
    qed
    moreover have "valid_sty c'" using Lam.prems(2) \<epsilon>' c' by auto
    moreover have "tail_only (SE (fmupd x c' m') t')" using Lam.prems(3) \<epsilon>' m' by simp
    ultimately have "SE (fmupd x c' m') t' \<triangleright> Lam x M : A \<rightarrow> B" by (rule sdtyping.Lam)
    then show ?thesis using \<epsilon>' m' by simp
  next
    case False
    have "E0 \<in> sinsts_env (SE m' t')" using E0 sub \<epsilon>' by blast
    then obtain \<rho> where t': "t' = TBnd \<rho>" and x\<rho>: "x |\<notin>| pvar \<rho>"
      using xE0 False by (rule binds_or_tail)
    have fin: "finite (Btv_env (SE m' (TBnd \<rho>)))" by (rule finite_Btv_env)
    obtain \<rho>' where \<rho>'new: "Inr \<rho>' \<notin> Btv_env (SE m' (TBnd \<rho>))" and p: "pvar \<rho>' = finsert x (pvar \<rho>)"
      using fresh_evar_set[OF fin] by blast
    have v': "valid_senv (SE m' (TBnd \<rho>))" and to': "tail_only (SE m' (TBnd \<rho>))"
      using Lam.prems(2,3) \<epsilon>' t' by simp_all
    have P': "sinsts_env (SE (fmupd x (smono A) m') (TBnd \<rho>')) = upd_insts x A (sinsts_env (SE m' (TBnd \<rho>)))"
      using v' to' False x\<rho> p \<rho>'new vA by (rule sinsts_env_LamU)
    have "SE (fmupd x (smono A) m') (TBnd \<rho>') \<triangleright> M : B"
    proof (rule Lam.IH)
      show "SE (fmupd x (smono A) m') (TBnd \<rho>') \<preceq>\<^sub>e SE (fmupd x (smono A) m) t"
        unfolding gen_inst_env_iff inst_P P' using sub \<epsilon>' t' by (simp add: upd_insts_mono)
      have "fmdom m' |\<subseteq>| pvar \<rho>" using v' by simp
      then show "valid_senv (SE (fmupd x (smono A) m') (TBnd \<rho>'))"
        using v' vA p by (auto split: if_splits)
      show "tail_only (SE (fmupd x (smono A) m') (TBnd \<rho>'))"
        using \<rho>'new by (rule tail_only_upd_fresh)
    qed
    then have "SE m' (TBnd \<rho>) \<triangleright> Lam x M : A \<rightarrow> B"
      using False x\<rho> p \<rho>'new to' by (rule sdtyping.LamU)
    then show ?thesis using \<epsilon>' t' by simp
  qed
next
  case (LamU x A m \<rho>' M B \<rho>)
  have vP: "valid_senv (SE (fmupd x (smono A) m) (TBnd \<rho>'))"
    using sdtyping_valid[OF LamU.hyps(1)] by simp
  have vA: "valid_ty A" using valid_senv_lookup[OF vP, of x "smono A"] by simp
  have v\<epsilon>: "valid_senv (SE m (TBnd \<rho>))" using sdtyping_valid[OF sdtyping.LamU[OF LamU.hyps]] by simp
  have inst_P: "sinsts_env (SE (fmupd x (smono A) m) (TBnd \<rho>')) = upd_insts x A (sinsts_env (SE m (TBnd \<rho>)))"
    using v\<epsilon> LamU.hyps(6) LamU.hyps(2-5) vA by (rule sinsts_env_LamU)
  have sub: "sinsts_env (SE m (TBnd \<rho>)) \<subseteq> sinsts_env \<epsilon>'"
    using LamU.prems(1) by (simp add: gen_inst_env_iff)
  obtain m' t' where \<epsilon>': "\<epsilon>' = SE m' t'" by (cases \<epsilon>')
  obtain E0 where E0: "E0 \<in> sinsts_env (SE m (TBnd \<rho>))" and xE0: "x |\<in>| edom E0"
    using LamU.hyps(3) by (rule sinsts_env_bind_x)
  show ?case
  proof (cases "x |\<in>| fmdom m'")
    case True
    then obtain c' where c': "fmlookup m' x = Some c'" by (auto simp: fmlookup_dom_iff)
    have m': "fmupd x c' m' = m'" using c' by (intro fmap_ext) auto
    have v': "valid_senv (SE (fmupd x c' m') t')" using LamU.prems(2) \<epsilon>' m' by simp
    have P': "sinsts_env (SE (fmupd x (smono A) m') t') = upd_insts x A (sinsts_env (SE (fmupd x c' m') t'))"
      using v' by (rule sinsts_env_Lam)
    have "SE (fmupd x (smono A) m') t' \<triangleright> M : B"
    proof (rule LamU.IH)
      show "SE (fmupd x (smono A) m') t' \<preceq>\<^sub>e SE (fmupd x (smono A) m) (TBnd \<rho>')"
        unfolding gen_inst_env_iff inst_P P' using sub \<epsilon>' m' by (simp add: upd_insts_mono)
      show "valid_senv (SE (fmupd x (smono A) m') t')" using v' vA by (auto split: if_splits)
      have "tail_only (SE (fmupd x c' m') t')" using LamU.prems(3) \<epsilon>' m' by simp
      then show "tail_only (SE (fmupd x (smono A) m') t')"
        by (cases t') (auto simp: tail_only_TBnd split: if_splits)
    qed
    moreover have "valid_sty c'" using LamU.prems(2) \<epsilon>' c' by auto
    moreover have "tail_only (SE (fmupd x c' m') t')" using LamU.prems(3) \<epsilon>' m' by simp
    ultimately have "SE (fmupd x c' m') t' \<triangleright> Lam x M : A \<rightarrow> B" by (rule sdtyping.Lam)
    then show ?thesis using \<epsilon>' m' by simp
  next
    case False
    have "E0 \<in> sinsts_env (SE m' t')" using E0 sub \<epsilon>' by blast
    then obtain \<rho>1 where t': "t' = TBnd \<rho>1" and x\<rho>1: "x |\<notin>| pvar \<rho>1"
      using xE0 False by (rule binds_or_tail)
    have fin: "finite (Btv_env (SE m' (TBnd \<rho>1)))" by (rule finite_Btv_env)
    obtain \<rho>2 where \<rho>2new: "Inr \<rho>2 \<notin> Btv_env (SE m' (TBnd \<rho>1))" and p2: "pvar \<rho>2 = finsert x (pvar \<rho>1)"
      using fresh_evar_set[OF fin] by blast
    have v': "valid_senv (SE m' (TBnd \<rho>1))" and to': "tail_only (SE m' (TBnd \<rho>1))"
      using LamU.prems(2,3) \<epsilon>' t' by simp_all
    have P': "sinsts_env (SE (fmupd x (smono A) m') (TBnd \<rho>2)) = upd_insts x A (sinsts_env (SE m' (TBnd \<rho>1)))"
      using v' to' False x\<rho>1 p2 \<rho>2new vA by (rule sinsts_env_LamU)
    have "SE (fmupd x (smono A) m') (TBnd \<rho>2) \<triangleright> M : B"
    proof (rule LamU.IH)
      show "SE (fmupd x (smono A) m') (TBnd \<rho>2) \<preceq>\<^sub>e SE (fmupd x (smono A) m) (TBnd \<rho>')"
        unfolding gen_inst_env_iff inst_P P' using sub \<epsilon>' t' by (simp add: upd_insts_mono)
      have "fmdom m' |\<subseteq>| pvar \<rho>1" using v' by simp
      then show "valid_senv (SE (fmupd x (smono A) m') (TBnd \<rho>2))"
        using v' vA p2 by (auto split: if_splits)
      show "tail_only (SE (fmupd x (smono A) m') (TBnd \<rho>2))"
        using \<rho>2new by (rule tail_only_upd_fresh)
    qed
    then have "SE m' (TBnd \<rho>1) \<triangleright> Lam x M : A \<rightarrow> B"
      using False x\<rho>1 p2 \<rho>2new to' by (rule sdtyping.LamU)
    then show ?thesis using \<epsilon>' t' by simp
  qed
qed


subsection \<open>Definition 21: quantifier distribution\<close>

text \<open>In an environment polytype each binding has its own quantifiers, so distributing the
  outermost quantifiers of \<open>\<forall>\<nu>\<^sub>1\<dots>\<forall>\<nu>\<^sub>m.E\<close> over the bindings is reading the scheme \<open>SE m t\<close> as
  the environment polytype with the bindings \<open>m\<close>: the binding of \<open>x\<^sub>i\<close> quantifies exactly the
  variables of both kinds that occur in it (\<open>{\<nu>\<^sub>1, \<dots>, \<nu>\<^sub>m} \<inter> Ftv(A\<^sub>i)\<close>).  A quantified tail
  becomes the quantified tail of the environment polytype, with the same prohibited variables
  (note H12); since it does not occur in the bindings (Definition 17), no quantifier is lost.\<close>

primrec dist_tail :: "stail \<Rightarrow> eptail" where
  "dist_tail (TFree \<rho>) = PFree \<rho>"
| "dist_tail (TBnd \<rho>) = PAll (pvar \<rho>)"

primrec dist :: "senv \<Rightarrow> envpoly" where
  "dist (SE m t) = EP m (dist_tail t)"

lemmas Definition_21 = dist.simps dist_tail.simps

lemma eptpvar_dist_tail [simp]: "eptpvar (dist_tail t) = pvar (strow t)"
  and eptail_ftv_dist_tail [simp]: "eptail_ftv (dist_tail t) = stail_ftv t"
  by (cases t; simp)+

lemma valid_dist [simp]: "valid_ep (dist \<epsilon>) \<longleftrightarrow> valid_senv \<epsilon>"
  by (cases \<epsilon>) simp

lemma Ftv_dist [simp]: "Ftv_ep (dist \<epsilon>) = Ftv_env \<epsilon>"
  by (cases \<epsilon>) simp

text \<open>The example after Definition 21:
  \<open>dist(\<forall>\<alpha>.\<forall>\<beta>.\<forall>\<gamma>.{x : \<alpha> \<rightarrow> \<alpha>}{y : \<alpha> \<rightarrow> \<beta>}\<rho>) = {x : \<forall>\<alpha>.\<alpha> \<rightarrow> \<alpha>}{y : \<forall>\<alpha>.\<forall>\<beta>.\<alpha> \<rightarrow> \<beta>}\<rho>\<close> (\<open>\<alpha>\<close>, \<open>\<beta>\<close> are the
  indices 0 and 1, and the vacuous \<open>\<forall>\<gamma>\<close> is not represented), and, for part 2, a quantified tail:
  \<open>dist(\<forall>\<alpha>.\<forall>\<rho>.{x : \<alpha> \<rightarrow> \<alpha>}\<rho>) = {x : \<forall>\<alpha>.\<alpha> \<rightarrow> \<alpha>}\<forall>\<rho>\<close>.\<close>

lemma example_4_1_dist:
  "dist (SE (fmupd x (SFun (SBnd 0) (SBnd 0)) (fmupd y (SFun (SBnd 0) (SBnd 1)) fmempty)) (TFree \<rho>)) =
    \<lblot>x : SFun (SBnd 0) (SBnd 0)\<rblot> \<lblot>y : SFun (SBnd 0) (SBnd 1)\<rblot> EP fmempty (PFree \<rho>)"
  by simp

lemma example_4_1_dist_tail:
  "dist (SE (fmupd x (SFun (SBnd 0) (SBnd 0)) fmempty) (TBnd \<rho>)) =
    \<lblot>x : SFun (SBnd 0) (SBnd 0)\<rblot> EP fmempty (PAll (pvar \<rho>))"
  by simp

subsection \<open>Lemma 4\<close>

text \<open>The cases Var and Id instantiate the quantified variables by rules TypeInst and EnvInst
  (\<open>mltyping_TypeInst_all\<close>, \<open>mltyping_EnvInst_all\<close>), and in case Id a quantified tail by rule
  TailInst; the environment polytype obtained is an environment monotype, which is the general
  monotype of the claim (note G23).  A variable that belongs to a quantified tail is typed by
  rules VarT and TypeInst, and the second form of rule Lam by rule LamT (note H13).  Case Comp
  closes the variables quantified by the closure that occur in a binding with rule EnvGen
  (\<open>mltyping_EnvGen_all\<close>): each of them occurs in the type of one binding only and not in the
  context (notes G21, G23, H9); a quantified tail is closed by rule TailGen.\<close>

lemma fmupd_fmdrop_same [simp]: "fmupd x v (fmdrop x m) = fmupd x v m"
  by (rule fmap_ext) simp

lemma fmmap_keys_const: "fmmap_keys (\<lambda>_. f) m = fmmap f m"
  by (rule fmap_ext) simp

lemma cl_name_gen: "cl_name (gen_tmap S) (gen_emap S) v = (if v \<in> S then Some v else None)"
  by (cases v) (simp_all add: gen_tmap_def gen_emap_def)

text \<open>An environment polytype distributed from \<open>\<epsilon>\<close> has the type of each instance of \<open>\<epsilon>\<close>.\<close>

lemma mltyping_sinst_env:
  assumes M: "\<Gamma> \<turnstile> M : UEnv (dist \<epsilon>)" and \<phi>: "valid_inst \<phi>"
  shows "\<Gamma> \<turnstile> M : UEnv (ep_mono (sinst_env \<phi> \<epsilon>))"
proof -
  obtain m t where \<epsilon>: "\<epsilon> = SE m t" by (cases \<epsilon>)
  have M0: "\<Gamma> \<turnstile> M : UEnv (EP m (dist_tail t))" using M \<epsilon> by simp
  have M1: "\<Gamma> \<turnstile> M : UEnv (EP (fmmap_keys (\<lambda>x \<sigma>. smono (sinst \<phi> \<sigma>)) m) (dist_tail t))"
    by (rule mltyping_EnvInst_all[where \<phi>s = "\<lambda>_. \<phi>", OF M0]) (rule \<phi>)
  have mm: "fmmap_keys (\<lambda>x \<sigma>. smono (sinst \<phi> \<sigma>)) m = fmmap smono (fmmap (sinst \<phi>) m)"
    by (rule fmap_ext) (simp add: option.map_comp o_def)
  show ?thesis
  proof (cases t)
    case (TFree \<rho>)
    then show ?thesis using M1 \<epsilon> mm by simp
  next
    case (TBnd \<rho>)
    have M1': "\<Gamma> \<turnstile> M : UEnv (EP (fmmap_keys (\<lambda>x \<sigma>. smono (sinst \<phi> \<sigma>)) m) (PAll (pvar \<rho>)))"
      using M1 TBnd by simp
    have "\<Gamma> \<turnstile> M : UEnv (EP (fmmap_keys (\<lambda>x \<sigma>. smono (sinst \<phi> \<sigma>)) m ++\<^sub>f fmmap smono (ebinds (snd \<phi> \<rho>)))
        (PFree (erow (snd \<phi> \<rho>))))"
      using M1' valid_instD(2)[OF \<phi>] valid_instD(3)[OF \<phi>] valid_instD(4)[OF \<phi>] by (rule mltyping.TailInst)
    then show ?thesis using \<epsilon> TBnd mm by (simp add: ep_mono_def)
  qed
qed

lemma dist_closure:
  "dist (closure H F) = EP (fmmap_keys (\<lambda>x \<sigma>. sgen (clos_vars H F) \<sigma>) (fmmap smono (ebinds H)))
     (if Inr (erow H) \<in> clos_vars H F then PAll (pvar (erow H)) else PFree (erow H))"
  unfolding closure_SE by (simp add: fmmap_keys_const)

theorem Lemma_4: "\<epsilon> \<triangleright> M : A \<Longrightarrow> dist \<epsilon> \<turnstile> M : ug (smono A)"
proof (induction rule: sdtyping.induct)
  case (Var \<epsilon> \<phi> x A)
  obtain m t where \<epsilon>: "\<epsilon> = SE m t" by (cases \<epsilon>)
  have v: "valid_senv (SE m t)" using Var.hyps(1) \<epsilon> by simp
  have lk: "elookup (sinst_env \<phi> (SE m t)) x = Some A" using Var.hyps(4) \<epsilon> by simp
  show ?case
  proof (cases "fmlookup m x")
    case (Some s)
    have A: "A = sinst \<phi> s" using lk elookup_sinst_env[OF v Var.hyps(3)] Some by simp
    have eq: "dist \<epsilon> = \<lblot>x : s\<rblot> (EP (fmdrop x m) (dist_tail t))"
      using \<epsilon> ep_split_lookup[OF Some] by simp
    have "\<lblot>x : s\<rblot> (EP (fmdrop x m) (dist_tail t)) \<turnstile> Var x : ug s"
    proof (rule mltyping.Var)
      show "valid_ep (\<lblot>x : s\<rblot> EP (fmdrop x m) (dist_tail t))"
        using Var.hyps(1) by (simp only: valid_dist flip: eq)
    qed simp
    then have "dist \<epsilon> \<turnstile> Var x : ug s" by (simp only: eq)
    then have "dist \<epsilon> \<turnstile> Var x : ug (smono (sinst \<phi> s))"
      using Var.hyps(3) by (rule mltyping_TypeInst_all)
    then show ?thesis using A by simp
  next
    case None
    then have lkt: "elookup (tinst \<phi> t) x = Some A" using lk elookup_sinst_env[OF v Var.hyps(3)] by simp
    then obtain \<rho> where t: "t = TBnd \<rho>" by (cases t) simp_all
    have lk\<rho>: "elookup (snd \<phi> \<rho>) x = Some A" using lkt t by simp
    then have "x |\<in>| edom (snd \<phi> \<rho>)" using elookup_None_iff[of "snd \<phi> \<rho>" x] by auto
    moreover have "edom (snd \<phi> \<rho>) |\<inter>| pvar \<rho> = {||}" using Var.hyps(3) by (rule valid_instD)
    ultimately have x\<rho>: "x |\<notin>| pvar \<rho>" by auto
    have vA: "valid_ty A" using valid_instD(2)[OF Var.hyps(3), of \<rho>] lk\<rho> by (rule valid_ty_elookup)
    have "EP m (PAll (pvar \<rho>)) \<turnstile> Var x : ug (smono A)"
      using v t None x\<rho> vA by (intro mltyping_VarT_inst) (simp_all add: fmdom_notI)
    then show ?thesis using \<epsilon> t by simp
  qed
next
  case (Lam x A m t M B c)
  have "\<lblot>x : smono A\<rblot> (EP (fmdrop x m) (dist_tail t)) \<turnstile> M : ug (smono B)"
    using Lam.IH by simp
  then have "\<lblot>x : c\<rblot> (EP (fmdrop x m) (dist_tail t)) \<turnstile> Lam x M : ug (smono (A \<rightarrow> B))"
    using Lam.hyps(2) by (intro mltyping.Lam) simp_all
  then show ?case by simp
next
  case (LamU x A m \<rho>' M B \<rho>)
  have "\<lblot>x : smono A\<rblot> (EP m (PAll (finsert x (pvar \<rho>)))) \<turnstile> M : ug (smono B)"
    using LamU.IH LamU.hyps(4) by simp
  then have "EP m (PAll (pvar \<rho>)) \<turnstile> Lam x M : ug (smono (A \<rightarrow> B))"
    using LamU.hyps(2,3) by (rule mltyping.LamT)
  then show ?case by simp
next
  case (App \<epsilon> M A B N)
  from App.IH(1) have "dist \<epsilon> \<turnstile> M : ug (smono (A \<rightarrow> B))" .
  moreover from App.IH(2) have "dist \<epsilon> \<turnstile> N : ug (smono A)" .
  ultimately show ?case by (rule mltyping.App)
next
  case (Id \<epsilon> \<phi>)
  have "dist \<epsilon> \<turnstile> Id : UEnv (dist \<epsilon>)" using Id.hyps(1) by (intro mltyping.Id) simp
  then have "dist \<epsilon> \<turnstile> Id : UEnv (ep_mono (sinst_env \<phi> \<epsilon>))"
    using Id.hyps(3) by (rule mltyping_sinst_env)
  then show ?case by (simp only: smono.simps ug_smono_env)
next
  case (Comp \<epsilon> N H M A)
  let ?Q = "clos_vars H (Ftv_env \<epsilon>)"
  let ?m = "fmmap smono (ebinds H)"
  have N: "dist \<epsilon> \<turnstile> N : UEnv (EP ?m (PFree (erow H)))"
    using Comp.IH(1) by (simp add: ep_mono_def)
  have N1: "dist \<epsilon> \<turnstile> N : UEnv (EP (fmmap_keys (\<lambda>x \<sigma>. sgen ?Q \<sigma>) ?m) (PFree (erow H)))"
  proof (rule mltyping_EnvGen_all[where gs = "\<lambda>_. gen_tmap ?Q" and hs = "\<lambda>_. gen_emap ?Q", OF N])
    show "pvar_keep (gen_emap ?Q)" for x :: var by simp
    show "v = v'" if "cl_name (gen_tmap ?Q) (gen_emap ?Q) v = Some w"
      "cl_name (gen_tmap ?Q) (gen_emap ?Q) v' = Some w" for v v' w
      using that by (simp add: cl_name_gen split: if_splits)
    show "w \<notin> Btv \<sigma>" if "fmlookup ?m x = Some \<sigma>" for x \<sigma> w
      using that by auto
    show "v \<notin> Ftv_ep (dist \<epsilon>) \<union> eptail_ftv (PFree (erow H)) \<and>
        (\<forall>y \<tau>. y \<noteq> x \<longrightarrow> fmlookup ?m y = Some \<tau> \<longrightarrow> v \<notin> Ftv \<tau>)"
      if x: "fmlookup ?m x = Some \<sigma>" and v: "v \<in> Ftv \<sigma>"
        and c: "cl_name (gen_tmap ?Q) (gen_emap ?Q) v \<noteq> None" for x \<sigma> v
    proof -
      from x obtain B where B: "elookup H x = Some B" "\<sigma> = smono B" by auto
      have vQ: "v \<in> ?Q" using c by (simp add: cl_name_gen split: if_splits)
      then have notF: "v \<notin> Ftv_env \<epsilon>" and op: "one_place H v" by (simp_all add: clos_vars_def)
      have vB: "v \<in> ftv B" using v B by simp
      have ntail: "v \<noteq> Inr (erow H)"
      proof
        assume "v = Inr (erow H)"
        with op B vB show False by (simp add: one_place_def)
      qed
      with op have uniq: "\<exists>!y. \<exists>A. elookup H y = Some A \<and> v \<in> ftv A" by (simp add: one_place_def)
      have "v \<notin> Ftv \<tau>" if "y \<noteq> x" "fmlookup ?m y = Some \<tau>" for y \<tau>
      proof
        assume "v \<in> Ftv \<tau>"
        moreover from that(2) obtain C where "elookup H y = Some C" "\<tau> = smono C" by auto
        ultimately have "elookup H y = Some C \<and> v \<in> ftv C" by simp
        with uniq B vB that(1) show False by blast
      qed
      with notF ntail show ?thesis by simp
    qed
  qed
  have "dist \<epsilon> \<turnstile> N : UEnv (dist (closure H (Ftv_env \<epsilon>)))"
  proof (cases "Inr (erow H) \<in> ?Q")
    case True
    have "Inr (erow H) \<notin> Ftv_env \<epsilon>" and op: "one_place H (Inr (erow H))"
      using True by (simp_all add: clos_vars_def)
    moreover have "Inr (erow H) \<notin> Ftv s" if "s \<in> fmran' (fmmap_keys (\<lambda>x \<sigma>. sgen ?Q \<sigma>) ?m)" for s
    proof -
      from that obtain x B where "elookup H x = Some B" and s: "s = sgen ?Q (smono B)"
        by (auto simp: fmlookup_ran'_iff)
      with op have "Inr (erow H) \<notin> ftv B" by (simp add: one_place_def)
      then show ?thesis using s by (simp add: Ftv_sgen)
    qed
    ultimately have "Inr (erow H) \<notin> Ftv_ep (dist \<epsilon>) \<union> (\<Union>s \<in> fmran' (fmmap_keys (\<lambda>x \<sigma>. sgen ?Q \<sigma>) ?m). Ftv s)"
      by simp
    with N1 have "dist \<epsilon> \<turnstile> N : UEnv (EP (fmmap_keys (\<lambda>x \<sigma>. sgen ?Q \<sigma>) ?m) (PAll (pvar (erow H))))"
      by (rule mltyping.TailGen)
    then show ?thesis using True by (simp only: dist_closure if_True)
  next
    case False
    then show ?thesis using N1 by (simp only: dist_closure if_False)
  qed
  then show ?case using Comp.IH(2) by (rule mltyping.Comp)
next
  case (Extn \<epsilon> M A N x C H)
  have "dist \<epsilon> \<turnstile> N : UEnv (\<lblot>x : smono C\<rblot> ep_mono H)"
    using Extn.IH(2) by (simp add: ep_mono_ext)
  then have "dist \<epsilon> \<turnstile> Extn M x N : UEnv (\<lblot>x : smono A\<rblot> ep_mono H)"
    using Extn.IH(1) Extn.hyps(3) by (intro mltyping.Extn) simp_all
  then show ?case by (simp add: ep_mono_ext)
qed


subsection \<open>Definition 22: quantifier collection\<close>

text \<open>Collecting the quantifiers of the bindings of an environment polytype at the outside
  must rename them apart (notes G24, H12): the bound index \<open>i\<close> of the binding of \<open>x\<close> becomes
  the index \<open>prod_encode (x, i)\<close>, and its bound environment type variable \<open>EVar X n\<close> becomes
  \<open>EVar X (prod_encode (Suc x, n))\<close>, with the same prohibited variables (\<open>collect_ren\<close>).  A
  quantified tail \<open>\<forall>\<rho>\<close> with \<open>PVar(\<rho>) = X\<close> becomes the bound tail \<open>EVar X 0\<close>, which is different
  from the renamed bound variables of the bindings; so the image satisfies the condition of
  Definition 17 (\<open>tail_only_collect\<close>).  The renamed variables of different bindings are
  different, and the free variables are not touched, so no quantifier captures a free
  variable.

  The function collect of the paper is \<open>qcollect\<close> (quantifier collection), to keep it apart
  from the constant \<open>BNF_Def.collect\<close>, as in part 1.  The names of the facts keep the word
  collect.\<close>

definition collect_ren :: "var \<Rightarrow> evar \<Rightarrow> evar" where
  "collect_ren x \<rho> = (case \<rho> of EVar X n \<Rightarrow> EVar X (prod_encode (Suc x, n)))"

primrec collect_tail :: "eptail \<Rightarrow> stail" where
  "collect_tail (PFree \<rho>) = TFree \<rho>"
| "collect_tail (PAll X) = TBnd (EVar X 0)"

primrec qcollect :: "envpoly \<Rightarrow> senv" where
  "qcollect (EP m T) =
     SE (fmmap_keys (\<lambda>x \<sigma>. srename (\<lambda>i. prod_encode (x, i)) (collect_ren x) \<sigma>) m) (collect_tail T)"

lemmas Definition_22 = qcollect.simps collect_tail.simps collect_ren_def

lemma fmmap_keys_fmempty [simp]: "fmmap_keys f fmempty = fmempty"
  by (rule fmap_ext) simp

lemma pvar_collect_ren [simp]: "pvar (collect_ren x \<rho>) = pvar \<rho>"
  by (cases \<rho>) (simp add: collect_ren_def)

lemma pvar_keep_fun_collect_ren [simp]: "pvar_keep_fun (collect_ren x)"
  by (simp add: pvar_keep_fun_def)

lemma collect_ren_inject [simp]: "collect_ren x \<rho> = collect_ren y \<rho>' \<longleftrightarrow> x = y \<and> \<rho> = \<rho>'"
  by (cases \<rho>; cases \<rho>') (auto simp: collect_ren_def)

lemma prod_encode_Suc_nonzero: "prod_encode (Suc x, n) \<noteq> 0"
  by (simp add: prod_encode_def)

lemma collect_ren_ne_tail [simp]: "collect_ren x \<rho> \<noteq> EVar X 0" "EVar X 0 \<noteq> collect_ren x \<rho>"
  by (cases \<rho>; simp add: collect_ren_def prod_encode_Suc_nonzero)+

lemma inj_prod_encode_Pair: "inj_on (\<lambda>i. prod_encode (x, i)) S"
  by (rule inj_onI) simp

lemma inj_collect_ren: "inj_on (collect_ren x) S"
  by (rule inj_onI) simp

text \<open>\<open>dist(collect(\<Gamma>))\<close> is \<open>\<Gamma>\<close> with the bound variables of each binding renamed injectively,
  and environment type variables to ones with the same prohibited variables; the tail is kept.\<close>

lemma dist_collect_tail [simp]: "dist_tail (collect_tail T) = T"
  by (cases T) simp_all

lemma dist_collect: "dist (qcollect \<Gamma>) = ep_rename (\<lambda>x i. prod_encode (x, i)) collect_ren \<Gamma>"
  by (cases \<Gamma>) (simp add: ep_rename_def)

lemma ren_ok_collect: "ren_ok (\<lambda>x i. prod_encode (x, i)) collect_ren \<Gamma>"
  by (simp add: ren_ok_def inj_prod_encode_Pair inj_collect_ren)

lemma valid_collect [simp]: "valid_senv (qcollect \<Gamma>) \<longleftrightarrow> valid_ep \<Gamma>"
proof -
  have "valid_senv (qcollect \<Gamma>) \<longleftrightarrow> valid_ep (dist (qcollect \<Gamma>))" by simp
  also have "\<dots> \<longleftrightarrow> valid_ep \<Gamma>"
    unfolding dist_collect by (rule valid_ep_rename) (rule pvar_keep_fun_collect_ren)
  finally show ?thesis .
qed

lemma Ftv_collect [simp]: "Ftv_env (qcollect \<Gamma>) = Ftv_ep \<Gamma>"
proof -
  have "Ftv_env (qcollect \<Gamma>) = Ftv_ep (dist (qcollect \<Gamma>))" by simp
  also have "\<dots> = Ftv_ep \<Gamma>" unfolding dist_collect by (rule Ftv_ep_rename)
  finally show ?thesis .
qed

lemma tail_only_collect [simp]: "tail_only (qcollect \<Gamma>)"
proof (cases \<Gamma>)
  case (EP m T)
  show ?thesis
  proof (cases T)
    case (PAll X)
    have "Inr (EVar X 0) \<notin> Btv (srename (\<lambda>i. prod_encode (x, i)) (collect_ren x) \<sigma>)" for x \<sigma>
      by (simp only: Btv_srename Inr_in_map_sum_image) simp
    then show ?thesis using EP PAll by (simp add: tail_only_TBnd)
  qed (simp add: EP)
qed

text \<open>The example after Definition 22: for \<open>\<epsilon> = \<forall>\<alpha>.{x : \<alpha> \<rightarrow> \<alpha>}{y : \<alpha> \<rightarrow> \<alpha>}\<rho>\<close>,
  \<open>collect(dist(\<epsilon>))\<close> is \<open>\<forall>\<alpha>\<^sub>1.\<forall>\<alpha>\<^sub>2.{x : \<alpha>\<^sub>1 \<rightarrow> \<alpha>\<^sub>1}{y : \<alpha>\<^sub>2 \<rightarrow> \<alpha>\<^sub>2}\<rho>\<close>, which is more general than \<open>\<epsilon>\<close>
  but not equivalent to it (for \<open>x \<noteq> y\<close>), as in part 1.  For part 2: the bound environment type
  variables of a binding and a quantified tail are renamed apart.\<close>

lemma example_4_1_collect_dist:
  fixes x y :: var and \<rho> :: evar
  assumes xy: "x \<noteq> y"
  defines "\<epsilon> \<equiv> SE (fmupd x (SFun (SBnd 0) (SBnd 0)) (fmupd y (SFun (SBnd 0) (SBnd 0)) fmempty)) (TFree \<rho>)"
  shows "qcollect (dist \<epsilon>) \<preceq>\<^sub>e \<epsilon>" and "\<not> \<epsilon> \<preceq>\<^sub>e qcollect (dist \<epsilon>)"
proof -
  let ?i = "prod_encode (x, 0)" and ?j = "prod_encode (y, 0)"
  have ij: "?i \<noteq> ?j" using xy by simp
  have cd: "qcollect (dist \<epsilon>) =
      SE (fmupd x (SFun (SBnd ?i) (SBnd ?i)) (fmupd y (SFun (SBnd ?j) (SBnd ?j)) fmempty)) (TFree \<rho>)"
    unfolding \<epsilon>_def by (simp add: fmmap_keys_fmupd')
  have inst_\<epsilon>: "sinst_env \<phi> \<epsilon> = Env (fmupd x (fst \<phi> 0 \<rightarrow> fst \<phi> 0) (fmupd y (fst \<phi> 0 \<rightarrow> fst \<phi> 0) fmempty)) \<rho>"
    for \<phi>
    unfolding \<epsilon>_def by (simp add: fmmap_fmupd)
  have inst_cd: "sinst_env \<phi> (qcollect (dist \<epsilon>)) =
      Env (fmupd x (fst \<phi> ?i \<rightarrow> fst \<phi> ?i) (fmupd y (fst \<phi> ?j \<rightarrow> fst \<phi> ?j) fmempty)) \<rho>" for \<phi>
    unfolding cd by (simp add: fmmap_fmupd)
  show "qcollect (dist \<epsilon>) \<preceq>\<^sub>e \<epsilon>"
    unfolding gen_inst_env_iff
  proof
    fix E
    assume "E \<in> sinsts_env \<epsilon>"
    then obtain \<phi> where \<phi>: "valid_inst \<phi>" and E: "E = sinst_env \<phi> \<epsilon>"
      unfolding sinsts_env_def by blast
    let ?\<phi> = "(\<lambda>_. fst \<phi> 0, snd \<phi>)"
    have "valid_inst ?\<phi>" using \<phi> by (simp add: valid_inst_def)
    moreover have "E = sinst_env ?\<phi> (qcollect (dist \<epsilon>))" using E by (simp add: inst_\<epsilon> inst_cd)
    ultimately show "E \<in> sinsts_env (qcollect (dist \<epsilon>))" unfolding sinsts_env_def by blast
  qed
  show "\<not> \<epsilon> \<preceq>\<^sub>e qcollect (dist \<epsilon>)"
  proof
    assume le: "\<epsilon> \<preceq>\<^sub>e qcollect (dist \<epsilon>)"
    let ?\<phi> = "(\<lambda>k. if k = ?i then TVar 0 else TVar 1, snd id_subst)"
    have "valid_inst ?\<phi>" by (simp add: valid_inst_def id_subst_def)
    then have "sinst_env ?\<phi> (qcollect (dist \<epsilon>)) \<in> sinsts_env (qcollect (dist \<epsilon>))"
      by (rule sinst_env_in_sinsts_env)
    with le have "sinst_env ?\<phi> (qcollect (dist \<epsilon>)) \<in> sinsts_env \<epsilon>" by (auto simp: gen_inst_env_iff)
    then obtain \<phi> where "sinst_env ?\<phi> (qcollect (dist \<epsilon>)) = sinst_env \<phi> \<epsilon>"
      unfolding sinsts_env_def by blast
    then have eq: "Env (fmupd x (TVar 0 \<rightarrow> TVar 0) (fmupd y (TVar 1 \<rightarrow> TVar 1) fmempty)) \<rho> =
        Env (fmupd x (fst \<phi> 0 \<rightarrow> fst \<phi> 0) (fmupd y (fst \<phi> 0 \<rightarrow> fst \<phi> 0) fmempty)) \<rho>"
      using ij by (simp add: inst_\<epsilon> inst_cd)
    have "fst \<phi> 0 = TVar 0"
      using arg_cong[OF eq, of "\<lambda>E. elookup E x"] by simp
    moreover have "fst \<phi> 0 = TVar 1"
      using arg_cong[OF eq, of "\<lambda>E. elookup E y"] xy by simp
    ultimately show False by simp
  qed
qed

lemma example_4_1_collect_tail:
  "qcollect (EP (fmupd x (SEnv (SE fmempty (TBnd (EVar Y n)))) fmempty) (PAll X)) =
    SE (fmupd x (SEnv (SE fmempty (TBnd (EVar Y (prod_encode (Suc x, n)))))) fmempty) (TBnd (EVar X 0))"
  by (simp add: fmmap_keys_fmupd' collect_ren_def)

subsection \<open>Lemma 5\<close>

text \<open>\<open>dist(collect(\<Gamma>))\<close> is \<open>\<Gamma>\<close> up to renaming of the bound variables of the bindings, where
  environment type variables are renamed to ones with the same prohibited variables (notes G24,
  H12; vacuous quantifiers are not represented, and a quantified tail has no name).  Such a
  renaming does not change the \<open>\<turnstile>\<close>-judgements with the environment polytype as the context
  (\<open>mltyping_ctx_rename_iff\<close>), as the added sentence of Lemma 5 says.\<close>

theorem Lemma_5: "dist (qcollect \<Gamma>) \<turnstile> M : \<E> \<longleftrightarrow> \<Gamma> \<turnstile> M : \<E>"
  unfolding dist_collect by (rule mltyping_ctx_rename_iff) (rule ren_ok_collect)


subsection \<open>Lemma 8: the substitution lemma for \<open>\<triangleright>\<close>\<close>

text \<open>Lemma 8 of Section 5.3 (notes G35 and H18).  Its proof does not use Lemmas 4--7, and the
  proof of Lemma 6 uses it (note G25), so it is proved here.  A type substitution does not touch
  the bound variables, so it commutes with the instantiations (\<open>sinst_env_ssubst\<close>) and with the
  unfolding of the second form of rule Lam.  The case of environment composition renames the
  variables of both kinds quantified by the closure to fresh ones before the substitution
  (\<open>\<theta>' = [\<nu>\<^sub>i := \<beta>\<^sub>i]\<theta>\<close>; an environment type variable to one with the same prohibited
  variables); the closure of the substituted type quantifies at least the fresh variables,
  which is enough by Lemma 3 (the equation (12) of the paper is weakened to \<open>\<le>\<close>, note G35).\<close>

lemma elookup_subst_none: "valid_subst \<theta> \<Longrightarrow> x |\<in>| pvar \<rho> \<Longrightarrow> elookup (snd \<theta> \<rho>) x = None"
  using valid_substD(3)[of \<theta> \<rho>] by (auto simp: elookup_None_iff)

lemma finite_ftv_ty [simp]: "finite (ftv A)" and finite_ftv_envty [simp]: "finite (ftv_env E)"
  using finite_Ftv[of "smono A"] finite_Ftv_env[of "smono_env E"] by simp_all

lemma finite_svar: "valid_subst \<theta> \<Longrightarrow> finite (svar \<theta>)"
  by (simp add: svar_def valid_substD(5))

lemma vimg_sover: "vimg (sover \<phi> S \<psi>) v = (if v \<in> S then vimg \<phi> v else vimg \<psi> v)"
  by (cases v) simp_all

text \<open>A type substitution keeps the condition of Definition 17: it keeps a bound tail and does
  not add bound variables.\<close>

lemma tail_only_ssubst: "tail_only e \<Longrightarrow> tail_only (ssubst_env \<theta> e)"
proof (cases e)
  case (SE m t)
  assume to: "tail_only e"
  show ?thesis
  proof (cases t)
    case (TBnd \<rho>)
    have "Inr \<rho> \<notin> Btv s" if "fmlookup (fmmap (ssubst \<theta>) m) x = Some s" for x s
    proof -
      from that obtain s0 where s0: "fmlookup m x = Some s0" and s: "s = ssubst \<theta> s0" by auto
      have "Inr \<rho> \<notin> Btv s0" using to SE TBnd s0 by (simp add: tail_only_TBnd)
      then show ?thesis using s Btv_ssubst_subset by blast
    qed
    then show ?thesis using SE TBnd by (simp add: tail_only_TBnd)
  qed (simp add: SE)
qed

text \<open>An instance of a substituted closure (\<open>sgen\<close> on a monotype): the instantiation on the
  quantified variables and the substitution on the others.\<close>

lemma sinst_ssubst_sgen: "sinst \<phi> (ssubst \<theta> (sgen S (smono B))) = tsubst (sover \<phi> S \<theta>) B"
  and sinst_env_ssubst_sgen:
    "sinst_env \<phi> (ssubst_env \<theta> (sgen_env S (smono_env E))) = esubst (sover \<phi> S \<theta>) E"
proof (induction B and E)
  case (TVar \<beta>)
  then show ?case by (simp add: gen_tmap_def)
next
  case (Env m \<rho>)
  have fm: "fmmap (\<lambda>A. sinst \<phi> (ssubst \<theta> (sgen S (smono A)))) m = fmmap (tsubst (sover \<phi> S \<theta>)) m"
  proof (rule fmap.map_cong0)
    fix A
    assume "A \<in> fmran' m"
    then show "sinst \<phi> (ssubst \<theta> (sgen S (smono A))) = tsubst (sover \<phi> S \<theta>) A"
      by (rule Env.IH)
  qed
  have id: "fmmap (\<lambda>A. sinst \<phi> (smono A)) n = n" for n :: "(var, ty) fmap"
    by (rule fmap.map_ident_strong) simp
  show ?case
    using fm id by (cases "Inr \<rho> \<in> S") (simp_all add: fmap.map_comp o_def gen_emap_def)
qed simp_all

text \<open>For a valid substitution and a valid type, the images of the variables of the type
  occur in the substituted type (no binding added by the substitution hides one of the
  type).\<close>

lemma ftv_row_esubst: "ftv_env (snd \<theta> (erow E)) \<subseteq> ftv_env (esubst \<theta> E)"
proof
  fix w
  assume w: "w \<in> ftv_env (snd \<theta> (erow E))"
  obtain m \<rho> where E: "E = Env m \<rho>" by (cases E)
  obtain n \<sigma> where n: "snd \<theta> \<rho> = Env n \<sigma>" by (cases "snd \<theta> \<rho>")
  have eq: "esubst \<theta> E = Env (fmmap (tsubst \<theta>) m ++\<^sub>f n) \<sigma>"
    using E n by simp
  from w E n consider "w = Inr \<sigma>" | y B where "fmlookup n y = Some B" "w \<in> ftv B"
    by (auto simp only: ftv_env_iff erow.simps)
  then show "w \<in> ftv_env (esubst \<theta> E)"
  proof cases
    case 1
    then show ?thesis unfolding eq ftv_env_iff by simp
  next
    case (2 y B)
    have "fmlookup (fmmap (tsubst \<theta>) m ++\<^sub>f n) y = Some B"
      using 2(1) by (simp add: fmdomI)
    then show ?thesis unfolding eq ftv_env_iff using 2(2) by blast
  qed
qed

lemma ftv_vimg_tsubst:
  "valid_subst \<theta> \<Longrightarrow> valid_ty B \<Longrightarrow> v \<in> ftv B \<Longrightarrow> ftv (vimg \<theta> v) \<subseteq> ftv (tsubst \<theta> B)"
  and ftv_vimg_esubst:
  "valid_subst \<theta> \<Longrightarrow> valid_env E \<Longrightarrow> v \<in> ftv_env E \<Longrightarrow> ftv (vimg \<theta> v) \<subseteq> ftv_env (esubst \<theta> E)"
proof (induction B and E)
  case (TVar \<beta>)
  then show ?case by auto
next
  case (TEnv E)
  then show ?case by auto
next
  case (TFun A B)
  then show ?case by auto
next
  case (Env m \<rho>)
  from Env.prems(3) consider "v = Inr \<rho>" | x A where "fmlookup m x = Some A" "v \<in> ftv A"
    by (auto simp only: ftv_env_iff)
  then show ?case
  proof cases
    case 1
    then show ?thesis
      using ftv_row_esubst[of \<theta> "Env m \<rho>"] by simp
  next
    case (2 x A)
    have A: "A \<in> fmran' m" using 2(1) by (rule fmran'I)
    have "valid_ty A" using Env.prems(2) 2(1) by auto
    then have sub: "ftv (vimg \<theta> v) \<subseteq> ftv (tsubst \<theta> A)"
      using Env.IH[OF A Env.prems(1)] 2(2) by blast
    have "x |\<in>| pvar \<rho>"
      using Env.prems(2) 2(1) by (auto intro: fmdomI)
    then have "elookup (snd \<theta> \<rho>) x = None"
      by (rule elookup_subst_none[OF Env.prems(1)])
    then have "x |\<notin>| edom (snd \<theta> \<rho>)"
      by (simp add: elookup_None_iff)
    with 2(1) have "fmlookup (fmmap (tsubst \<theta>) m ++\<^sub>f ebinds (snd \<theta> \<rho>)) x = Some (tsubst \<theta> A)"
      by simp
    then have "tsubst \<theta> A \<in> fmran' (fmmap (tsubst \<theta>) m ++\<^sub>f ebinds (snd \<theta> \<rho>))"
      by (rule fmran'I)
    then have "ftv (tsubst \<theta> A) \<subseteq> ftv_env (Env (fmmap (tsubst \<theta>) m ++\<^sub>f ebinds (snd \<theta> \<rho>)) (erow (snd \<theta> \<rho>)))"
      by (rule ftv_sub_ftv_env)
    then have "ftv (tsubst \<theta> A) \<subseteq> ftv_env (esubst \<theta> (Env m \<rho>))"
      by (simp only: esubst.simps)
    with sub show ?thesis by blast
  qed
qed

text \<open>The renaming of the quantified variables to fresh ones outside a finite set \<open>X\<close>: a general
  type variable to a fresh one, and an environment type variable to a fresh one with the same
  prohibited variables (\<open>ren_var\<close>, \<open>ren_subst\<close>).\<close>

definition ren_var :: "(tvar + evar) set \<Rightarrow> tvar + evar \<Rightarrow> tvar + evar" where
  "ren_var X = map_sum (fresh_tvar {\<alpha>. Inl \<alpha> \<in> X}) (fresh_ev {\<rho>. Inr \<rho> \<in> X} 0)"

definition ren_subst :: "(tvar + evar) set \<Rightarrow> (tvar + evar) set \<Rightarrow> subst \<Rightarrow> subst" where
  "ren_subst X Q \<theta> =
     sover (\<lambda>\<alpha>. TVar (fresh_tvar {\<alpha>. Inl \<alpha> \<in> X} \<alpha>), \<lambda>\<rho>. Env fmempty (fresh_ev {\<rho>. Inr \<rho> \<in> X} 0 \<rho>)) Q \<theta>"

lemma vimg_ren_subst: "vimg (ren_subst X Q \<theta>) v = (if v \<in> Q then var_ty (ren_var X v) else vimg \<theta> v)"
  by (cases v) (simp_all add: ren_subst_def ren_var_def)

lemma ren_var_notin: "finite X \<Longrightarrow> ren_var X v \<notin> X"
proof (cases v)
  case (Inl \<alpha>)
  assume "finite X"
  then have "fresh_tvar {\<alpha>. Inl \<alpha> \<in> X} \<alpha> \<notin> {\<alpha>. Inl \<alpha> \<in> X}" by (intro fresh_tvar_notin) simp
  then show ?thesis using Inl by (simp add: ren_var_def)
next
  case (Inr \<rho>)
  assume "finite X"
  then have "fresh_ev {\<rho>. Inr \<rho> \<in> X} 0 \<rho> \<notin> {\<rho>. Inr \<rho> \<in> X}" by (intro fresh_ev_notin) simp
  then show ?thesis using Inr by (simp add: ren_var_def)
qed

lemma inj_ren_var: "inj (ren_var X)"
proof (rule injI)
  fix u v
  assume "ren_var X u = ren_var X v"
  then show "u = v"
    by (cases u; cases v) (simp_all add: ren_var_def inj_eq[OF inj_fresh_tvar])
qed

lemma valid_ren_subst: "valid_subst \<theta> \<Longrightarrow> finite Q \<Longrightarrow> valid_subst (ren_subst X Q \<theta>)"
  unfolding ren_subst_def by (rule valid_subst_sover) (simp_all add: valid_inst_def)

text \<open>The renamed quantified variables are quantified by the closure of the substituted
  environment monotype, for any finite set \<open>F'\<close> of avoided variables in \<open>X\<close>: each of them is
  in one place, where the variable it renames was.\<close>

lemma closure_ren_subst:
  assumes \<theta>: "valid_subst \<theta>" and H: "valid_env H" and finX: "finite X"
    and X: "ftv_env H \<subseteq> X" "svar \<theta> \<subseteq> X" "F' \<subseteq> X"
  shows "ren_var X ` clos_vars H F \<subseteq> clos_vars (esubst (ren_subst X (clos_vars H F) \<theta>) H) F'"
proof
  fix \<gamma>
  assume "\<gamma> \<in> ren_var X ` clos_vars H F"
  then obtain v where vQ: "v \<in> clos_vars H F" and \<gamma>: "\<gamma> = ren_var X v" by blast
  let ?Q = "clos_vars H F"
  let ?\<theta>' = "ren_subst X ?Q \<theta>"
  let ?H' = "esubst ?\<theta>' H"
  have v': "valid_subst ?\<theta>'" using \<theta> by (rule valid_ren_subst) simp
  have \<gamma>X: "\<gamma> \<notin> X" unfolding \<gamma> using finX by (rule ren_var_notin)
  have vimg\<gamma>: "vimg ?\<theta>' v = var_ty \<gamma>" using vQ \<gamma> by (simp add: vimg_ren_subst)
  have K: "u = v" if u: "u \<in> ftv_env H" and g: "\<gamma> \<in> ftv (vimg ?\<theta>' u)" for u
  proof (cases "u \<in> ?Q")
    case True
    then have "\<gamma> = ren_var X u" using g by (simp add: vimg_ren_subst)
    then show ?thesis using \<gamma> inj_ren_var by (auto dest: injD)
  next
    case False
    then have g': "\<gamma> \<in> ftv (vimg \<theta> u)" using g by (simp add: vimg_ren_subst)
    show ?thesis
    proof (cases "u \<in> sdom \<theta>")
      case True
      then have "ftv (vimg \<theta> u) \<subseteq> svar \<theta>" by (rule ftv_vimg_subset_svar)
      with g' X(2) \<gamma>X show ?thesis by blast
    next
      case False
      then have "vimg \<theta> u = var_ty u" by (simp add: in_sdom_vimg)
      with g' have "\<gamma> = u" by simp
      with u X(1) \<gamma>X show ?thesis by blast
    qed
  qed
  obtain h \<rho> where Hdef: "H = Env h \<rho>" by (cases H)
  have ftvC: "ftv C \<subseteq> ftv_env H" if "fmlookup h y = Some C" for y C
    using that Hdef ftv_elookup_subset[of H y C] by simp
  have \<rho>H: "Inr \<rho> \<in> ftv_env H" using Hdef by simp
  have lookup': "elookup ?H' y = (if y |\<in>| edom (snd ?\<theta>' \<rho>) then elookup (snd ?\<theta>' \<rho>) y
      else map_option (tsubst ?\<theta>' ) (fmlookup h y))" for y
    using Hdef by (simp add: elookup_esubst)
  have row_ftv: "ftv_env (snd ?\<theta>' \<rho>) = ftv (vimg ?\<theta>' (Inr \<rho>))" by simp
  have one: "one_place ?H' \<gamma>"
  proof (cases "v = Inr (erow H)")
    case True
    then have v\<rho>: "v = Inr \<rho>" using Hdef by simp
    have none: "v \<notin> ftv A" if "elookup H x = Some A" for x A
      using vQ True that by (simp add: clos_vars_def one_place_def)
    have sn: "snd ?\<theta>' \<rho> = Env fmempty (fresh_ev {\<rho>. Inr \<rho> \<in> X} 0 \<rho>)"
      using vQ v\<rho> by (simp add: ren_subst_def)
    have row: "\<gamma> = Inr (erow ?H')" using \<gamma> v\<rho> sn Hdef by (simp add: ren_var_def)
    have "\<gamma> \<notin> ftv A" if "elookup ?H' y = Some A" for y A
    proof
      assume gA: "\<gamma> \<in> ftv A"
      from that obtain C where C: "fmlookup h y = Some C" and A: "A = tsubst ?\<theta>' C"
        using lookup'[of y] sn by (auto split: if_splits)
      from gA A obtain u where u: "u \<in> ftv C" and gu: "\<gamma> \<in> ftv (vimg ?\<theta>' u)"
        using ftv_tsubst by blast
      have "u = v" using ftvC[OF C] u gu by (intro K) blast+
      with u none[of y C] C Hdef show False by simp
    qed
    then show ?thesis using row by (simp add: one_place_def)
  next
    case False
    then have v\<rho>: "v \<noteq> Inr \<rho>" using Hdef by simp
    from vQ False have "\<exists>!x. \<exists>A. elookup H x = Some A \<and> v \<in> ftv A"
      by (simp add: clos_vars_def one_place_def)
    then obtain x B where hx: "elookup H x = Some B" and vB: "v \<in> ftv B"
      and uniq: "\<And>y C. elookup H y = Some C \<Longrightarrow> v \<in> ftv C \<Longrightarrow> y = x"
      by blast
    have not_row: "\<gamma> \<noteq> Inr (erow ?H')"
    proof
      assume "\<gamma> = Inr (erow ?H')"
      then have "\<gamma> \<in> ftv_env (snd ?\<theta>' \<rho>)" using Hdef by (cases "snd ?\<theta>' \<rho>") simp
      then have "\<gamma> \<in> ftv (vimg ?\<theta>' (Inr \<rho>))" by simp
      then have "Inr \<rho> = v" using \<rho>H by (intro K)
      with v\<rho> show False by simp
    qed
    have vH: "valid_ty B" using H hx by (rule valid_ty_elookup)
    have ex: "elookup ?H' x = Some (tsubst ?\<theta>' B) \<and> \<gamma> \<in> ftv (tsubst ?\<theta>' B)"
    proof
      show "elookup ?H' x = Some (tsubst ?\<theta>' B)" using v' H hx by (rule elookup_esubst_valid)
      have "ftv (vimg ?\<theta>' v) \<subseteq> ftv (tsubst ?\<theta>' B)" using v' vH vB by (rule ftv_vimg_tsubst)
      then show "\<gamma> \<in> ftv (tsubst ?\<theta>' B)" using vimg\<gamma> by simp
    qed
    have un: "y = x" if y: "elookup ?H' y = Some C'" and gC: "\<gamma> \<in> ftv C'" for y C'
    proof (cases "y |\<in>| edom (snd ?\<theta>' \<rho>)")
      case True
      then have "elookup (snd ?\<theta>' \<rho>) y = Some C'" using y lookup'[of y] by simp
      then have "ftv C' \<subseteq> ftv_env (snd ?\<theta>' \<rho>)" by (rule ftv_elookup_subset)
      then have "\<gamma> \<in> ftv (vimg ?\<theta>' (Inr \<rho>))" using gC by auto
      then have "Inr \<rho> = v" using \<rho>H by (intro K)
      with v\<rho> show ?thesis by simp
    next
      case False
      then obtain C where C: "fmlookup h y = Some C" and C': "C' = tsubst ?\<theta>' C"
        using y lookup'[of y] by auto
      from gC C' obtain u where u: "u \<in> ftv C" and gu: "\<gamma> \<in> ftv (vimg ?\<theta>' u)"
        using ftv_tsubst by blast
      have "u = v" using ftvC[OF C] u gu by (intro K) blast+
      then have "v \<in> ftv C" using u by simp
      then show ?thesis using uniq[of y C] C Hdef by simp
    qed
    have "\<exists>!y. \<exists>A. elookup ?H' y = Some A \<and> \<gamma> \<in> ftv A"
      using ex un by blast
    then show ?thesis using not_row by (simp add: one_place_def)
  qed
  moreover have "\<gamma> \<notin> F'" using X(3) \<gamma>X by blast
  ultimately show "\<gamma> \<in> clos_vars ?H' F'" by (simp add: clos_vars_def)
qed

text \<open>Renaming the variables quantified by the closure \<open>\<forall>(H, F)\<close> to fresh ones outside a finite set
  \<open>X \<supseteq> F' \<union> Ftv(H) \<union> var(\<theta>)\<close>, and then applying \<open>\<theta>\<close>, gives a closure with the set \<open>F'\<close> of
  avoided variables that is at least as general as \<open>\<forall>(H, F)\<theta>\<close>, since the fresh variables avoid
  \<open>F'\<close> (formalization only).  It is used, through
  \<open>closure_ren_le\<close>, for Lemma 8 and in the proof of Lemma 7, and directly in the case \<open>M \<circ> N\<close> of
  Theorem 9 (\<open>Comp_typing_ren\<close> of theory \<open>Infer\<close>), where the fresh variables must also avoid a
  given finite set.\<close>

lemma closure_ren_subst_le:
  assumes \<theta>: "valid_subst \<theta>" and H: "valid_env H" and finX: "finite X"
    and X: "F' \<union> ftv_env H \<union> svar \<theta> \<subseteq> X"
  shows "closure (esubst (ren_subst X (clos_vars H F) \<theta>) H) F' \<preceq>\<^sub>e ssubst_env \<theta> (closure H F)"
  unfolding gen_inst_env_iff
proof
  let ?Q = "clos_vars H F"
  let ?\<theta>' = "ren_subst X ?Q \<theta>"
  let ?H' = "esubst ?\<theta>' H"
  let ?Q' = "clos_vars ?H' F'"
  have Q': "ren_var X ` ?Q \<subseteq> ?Q'"
    by (rule closure_ren_subst[OF \<theta> H finX]) (use X in auto)
  fix E
  assume "E \<in> sinsts_env (ssubst_env \<theta> (closure H F))"
  then obtain \<phi> where \<phi>: "valid_inst \<phi>" and E: "E = sinst_env \<phi> (ssubst_env \<theta> (closure H F))"
    unfolding sinsts_env_def by blast
  have E1: "E = esubst (sover \<phi> ?Q \<theta>) H"
    using E by (simp add: closure_def sinst_env_ssubst_sgen)
  define pl where "pl = fresh_tvar {\<alpha>. Inl \<alpha> \<in> X}"
  define pr where "pr = fresh_ev {\<rho>. Inr \<rho> \<in> X} 0"
  have rv: "ren_var X = map_sum pl pr" by (simp add: ren_var_def pl_def pr_def)
  have injl: "inj pl" unfolding pl_def by (rule inj_fresh_tvar)
  have injr: "inj pr" by (rule injI) (simp add: pr_def)
  have ppr: "pvar (pr \<rho>) = pvar \<rho>" for \<rho> by (simp add: pr_def)
  define \<phi>' where "\<phi>' = (\<lambda>\<beta>. if \<beta> \<in> pl ` {\<alpha>. Inl \<alpha> \<in> ?Q} then fst \<phi> (inv pl \<beta>) else TVar \<beta>,
    \<lambda>\<rho>'. if \<rho>' \<in> pr ` {\<rho>. Inr \<rho> \<in> ?Q} then snd \<phi> (inv pr \<rho>') else Env fmempty \<rho>')"
  have \<phi>'_ren: "vimg \<phi>' (ren_var X u) = vimg \<phi> u" if "u \<in> ?Q" for u
    using that injl injr by (cases u) (auto simp: \<phi>'_def rv)
  have \<phi>'_other: "vimg \<phi>' w = var_ty w" if "w \<notin> ren_var X ` ?Q" for w
  proof (cases w)
    case (Inl \<beta>)
    have "\<beta> \<notin> pl ` {\<alpha>. Inl \<alpha> \<in> ?Q}"
    proof
      assume "\<beta> \<in> pl ` {\<alpha>. Inl \<alpha> \<in> ?Q}"
      then obtain \<alpha> where "Inl \<alpha> \<in> ?Q" "\<beta> = pl \<alpha>" by blast
      then have "w \<in> ren_var X ` ?Q" using Inl by (auto simp: rv intro: image_eqI[of _ _ "Inl \<alpha>"])
      with that show False by blast
    qed
    then show ?thesis using Inl by (simp add: \<phi>'_def)
  next
    case (Inr \<rho>')
    have "\<rho>' \<notin> pr ` {\<rho>. Inr \<rho> \<in> ?Q}"
    proof
      assume "\<rho>' \<in> pr ` {\<rho>. Inr \<rho> \<in> ?Q}"
      then obtain \<rho> where "Inr \<rho> \<in> ?Q" "\<rho>' = pr \<rho>" by blast
      then have "w \<in> ren_var X ` ?Q" using Inr by (auto simp: rv intro: image_eqI[of _ _ "Inr \<rho>"])
      with that show False by blast
    qed
    then show ?thesis using Inr by (simp add: \<phi>'_def)
  qed
  have v\<phi>': "valid_inst \<phi>'"
  proof -
    have "valid_ty (fst \<phi>' \<beta>)" for \<beta> using \<phi> by (simp add: \<phi>'_def valid_instD)
    moreover have "valid_env (snd \<phi>' \<rho>') \<and> edom (snd \<phi>' \<rho>') |\<inter>| pvar \<rho>' = {||} \<and>
        pvar \<rho>' |\<subseteq>| pvar (erow (snd \<phi>' \<rho>'))" for \<rho>'
    proof (cases "\<rho>' \<in> pr ` {\<rho>. Inr \<rho> \<in> ?Q}")
      case True
      then obtain \<rho> where \<rho>': "\<rho>' = pr \<rho>" by blast
      have "snd \<phi>' \<rho>' = snd \<phi> \<rho>" using True \<rho>' injr by (simp add: \<phi>'_def)
      then show ?thesis unfolding \<rho>' ppr using \<phi> by (simp add: valid_instD)
    next
      case False
      then show ?thesis by (simp add: \<phi>'_def)
    qed
    ultimately show ?thesis by (simp add: valid_inst_def)
  qed
  let ?\<psi> = "srestrict \<phi>' ?Q'"
  have \<psi>X: "vimg ?\<psi> w = var_ty w" if "w \<in> X" for w
  proof -
    have "w \<notin> ren_var X ` ?Q" using that ren_var_notin[OF finX] by blast
    then show ?thesis by (simp add: vimg_srestrict \<phi>'_other)
  qed
  have "esubst (?\<theta>' \<circ>\<^sub>s ?\<psi>) H = esubst (sover \<phi> ?Q \<theta>) H"
  proof (rule esubst_cong)
    show "sagree (?\<theta>' \<circ>\<^sub>s ?\<psi>) (sover \<phi> ?Q \<theta>) (ftv_env H)"
      unfolding sagree_vimg
    proof
      fix u
      assume uH: "u \<in> ftv_env H"
      show "vimg (?\<theta>' \<circ>\<^sub>s ?\<psi>) u = vimg (sover \<phi> ?Q \<theta>) u"
      proof (cases "u \<in> ?Q")
        case True
        have "ren_var X u \<in> ?Q'" using Q' True by blast
        then show ?thesis using True by (simp add: vimg_ren_subst vimg_srestrict \<phi>'_ren vimg_sover)
      next
        case False
        have "ftv (vimg \<theta> u) \<subseteq> X"
        proof (cases "u \<in> sdom \<theta>")
          case True
          then show ?thesis using ftv_vimg_subset_svar[OF True] X by auto
        next
          case False
          then have "vimg \<theta> u = var_ty u" by (simp add: in_sdom_vimg)
          then show ?thesis using uH X by auto
        qed
        then have "sdom ?\<psi> \<inter> ftv (vimg \<theta> u) = {}"
          using \<psi>X by (auto simp: in_sdom_vimg)
        then have "tsubst ?\<psi> (vimg \<theta> u) = vimg \<theta> u" by (rule tsubst_idle)
        then show ?thesis using False by (simp add: vimg_ren_subst vimg_sover)
      qed
    qed
  qed
  then have "E = sinst_env \<phi>' (closure ?H' F')"
    using E1 by (simp add: sinst_env_closure esubst_scomp)
  with v\<phi>' show "E \<in> sinsts_env (closure ?H' F')"
    unfolding sinsts_env_def by blast
qed

text \<open>The same with the fresh variables outside \<open>F'\<close>, the variables of \<open>H\<close> and \<open>var(\<theta>)\<close>: the
  renamed substitution agrees with \<open>\<theta>\<close> outside the quantified variables.\<close>

lemma closure_ren_le:
  assumes \<theta>: "valid_subst \<theta>" and H: "valid_env H" and F': "finite F'"
  obtains \<theta>' where "valid_subst \<theta>'" and "\<forall>v. v \<notin> clos_vars H F \<longrightarrow> vimg \<theta>' v = vimg \<theta> v"
    and "closure (esubst \<theta>' H) F' \<preceq>\<^sub>e ssubst_env \<theta> (closure H F)"
proof -
  let ?Q = "clos_vars H F"
  define X where "X = F' \<union> ftv_env H \<union> svar \<theta>"
  have finX: "finite X" using F' finite_svar[OF \<theta>] by (simp add: X_def)
  let ?\<theta>' = "ren_subst X ?Q \<theta>"
  have v': "valid_subst ?\<theta>'" using \<theta> by (rule valid_ren_subst) simp
  have agree: "\<forall>v. v \<notin> ?Q \<longrightarrow> vimg ?\<theta>' v = vimg \<theta> v"
    by (simp add: vimg_ren_subst)
  have le: "closure (esubst ?\<theta>' H) F' \<preceq>\<^sub>e ssubst_env \<theta> (closure H F)"
    by (rule closure_ren_subst_le[OF \<theta> H finX]) (simp add: X_def)
  show ?thesis using v' agree le by (rule that)
qed

lemma Lemma_8_Comp_le:
  assumes \<theta>: "valid_subst \<theta>" and H: "valid_env H"
  obtains \<theta>' where "valid_subst \<theta>'" and "ssubst_env \<theta>' \<epsilon> = ssubst_env \<theta> \<epsilon>"
    and "closure (esubst \<theta>' H) (Ftv_env (ssubst_env \<theta> \<epsilon>)) \<preceq>\<^sub>e ssubst_env \<theta> (closure H (Ftv_env \<epsilon>))"
proof -
  obtain \<theta>' where v': "valid_subst \<theta>'"
    and agree: "\<forall>v. v \<notin> clos_vars H (Ftv_env \<epsilon>) \<longrightarrow> vimg \<theta>' v = vimg \<theta> v"
    and le: "closure (esubst \<theta>' H) (Ftv_env (ssubst_env \<theta> \<epsilon>)) \<preceq>\<^sub>e ssubst_env \<theta> (closure H (Ftv_env \<epsilon>))"
    by (rule closure_ren_le[OF \<theta> H finite_Ftv_env])
  have "ssubst_env \<theta>' \<epsilon> = ssubst_env \<theta> \<epsilon>"
  proof (rule ssubst_env_cong)
    show "sagree \<theta>' \<theta> (Ftv_env \<epsilon>)"
      unfolding sagree_vimg
    proof
      fix v
      assume "v \<in> Ftv_env \<epsilon>"
      then have "v \<notin> clos_vars H (Ftv_env \<epsilon>)" by (simp add: clos_vars_def)
      then show "vimg \<theta>' v = vimg \<theta> v" using agree by blast
    qed
  qed
  with v' le show ?thesis by (intro that)
qed

text \<open>An instantiation restricted to a finite set is a type substitution.\<close>

lemma valid_subst_srestrict_inst: "valid_inst \<phi> \<Longrightarrow> finite S \<Longrightarrow> valid_subst (srestrict \<phi> S)"
proof -
  assume \<phi>: "valid_inst \<phi>" and S: "finite S"
  have "finite (sdom (srestrict \<phi> S))" using S by (simp add: sdom_srestrict)
  moreover have "valid_ty (fst (srestrict \<phi> S) \<alpha>)" for \<alpha>
    using \<phi> by (simp add: srestrict_def valid_instD)
  moreover have "valid_env (snd (srestrict \<phi> S) \<rho>) \<and> edom (snd (srestrict \<phi> S) \<rho>) |\<inter>| pvar \<rho> = {||} \<and>
      pvar \<rho> |\<subseteq>| pvar (erow (snd (srestrict \<phi> S) \<rho>))" for \<rho>
    using \<phi> by (simp add: srestrict_def valid_instD)
  ultimately show ?thesis by (simp add: valid_subst_def)
qed

text \<open>The closure is monotone under type substitutions (notes H9 and H20): \<open>\<forall>(H, \<epsilon>)\<theta> \<le> \<forall>(H\<theta>, \<epsilon>\<theta>)\<close>.
  A variable that the closure of \<open>H\<close> does not quantify is avoided or in two places of \<open>H\<close>; then
  the variables of its image are avoided or in two places of \<open>H\<theta>\<close>, since for a valid \<open>\<theta>\<close> and a
  valid \<open>H\<close> no binding of \<open>H\<close> is hidden by a binding of the image of the tail.\<close>

lemma not_clos_vars_esubst:
  assumes \<theta>: "valid_subst \<theta>" and H: "valid_env H" and uH: "u \<in> ftv_env H"
    and uQ: "u \<notin> clos_vars H F" and F': "\<And>v. v \<in> F \<Longrightarrow> ftv (vimg \<theta> v) \<subseteq> F'"
    and w: "w \<in> ftv (vimg \<theta> u)"
  shows "w \<notin> clos_vars (esubst \<theta> H) F'"
proof
  assume wQ: "w \<in> clos_vars (esubst \<theta> H) F'"
  let ?H' = "esubst \<theta> H"
  have wF': "w \<notin> F'" and op: "one_place ?H' w" using wQ by (simp_all add: clos_vars_def)
  have img: "w \<in> ftv T'" if x: "elookup H x = Some T" and uT: "u \<in> ftv T"
    and T': "elookup ?H' x = Some T'" for x T T'
  proof -
    have "valid_ty T" using H x by (rule valid_ty_elookup)
    then have "ftv (vimg \<theta> u) \<subseteq> ftv (tsubst \<theta> T)" using \<theta> uT by (intro ftv_vimg_tsubst)
    moreover have "elookup ?H' x = Some (tsubst \<theta> T)" using \<theta> H x by (rule elookup_esubst_valid)
    ultimately show ?thesis using w T' by auto
  qed
  have lk': "elookup ?H' x = Some (tsubst \<theta> T)" if "elookup H x = Some T" for x T
    using \<theta> H that by (rule elookup_esubst_valid)
  have two: "False" if x: "elookup H x = Some Tx" "u \<in> ftv Tx" and y: "elookup H y = Some Ty" "u \<in> ftv Ty"
    and xy: "x \<noteq> y" for x y Tx Ty
  proof -
    have wx: "w \<in> ftv (tsubst \<theta> Tx)" using img[OF x lk'[OF x(1)]] .
    have wy: "w \<in> ftv (tsubst \<theta> Ty)" using img[OF y lk'[OF y(1)]] .
    show False
    proof (cases "w = Inr (erow ?H')")
      case True
      with op lk'[OF x(1)] wx show False by (simp add: one_place_def)
    next
      case False
      with op have "\<exists>!z. \<exists>B. elookup ?H' z = Some B \<and> w \<in> ftv B" by (simp add: one_place_def)
      with lk'[OF x(1)] wx lk'[OF y(1)] wy xy show False by blast
    qed
  qed
  have "u \<notin> F"
  proof
    assume "u \<in> F"
    then have "ftv (vimg \<theta> u) \<subseteq> F'" by (rule F')
    with w wF' show False by blast
  qed
  with uQ have nop: "\<not> one_place H u" by (simp add: clos_vars_def)
  show False
  proof (cases "u = Inr (erow H)")
    case True
    with nop obtain x T where x: "elookup H x = Some T" and uT: "u \<in> ftv T"
      by (auto simp: one_place_def)
    have wx: "w \<in> ftv (tsubst \<theta> T)" using img[OF x uT lk'[OF x]] .
    have "w \<in> ftv_env (snd \<theta> (erow H))" using w True by simp
    then consider "w = Inr (erow (snd \<theta> (erow H)))" | z B where "elookup (snd \<theta> (erow H)) z = Some B" "w \<in> ftv B"
      by (cases "snd \<theta> (erow H)") (auto simp: ftv_env_iff)
    then show False
    proof cases
      case 1
      then have "w = Inr (erow ?H')" by simp
      with op lk'[OF x] wx show False by (simp add: one_place_def)
    next
      case (2 z B)
      have zH: "z |\<in>| edom (snd \<theta> (erow H))" using 2(1) elookup_None_iff[of "snd \<theta> (erow H)" z] by auto
      have "x |\<in>| edom H" using x elookup_None_iff[of H x] by auto
      then have xz: "x \<noteq> z" using zH esubst_disjoint[OF \<theta> H] by auto
      have lz: "elookup ?H' z = Some B" using 2(1) zH by (simp add: elookup_esubst)
      show False
      proof (cases "w = Inr (erow ?H')")
        case True
        with op lk'[OF x] wx show False by (simp add: one_place_def)
      next
        case False
        with op have "\<exists>!z. \<exists>B. elookup ?H' z = Some B \<and> w \<in> ftv B" by (simp add: one_place_def)
        with lk'[OF x] wx lz 2(2) xz show False by blast
      qed
    qed
  next
    case False
    with nop have nuniq: "\<not> (\<exists>!x. \<exists>A. elookup H x = Some A \<and> u \<in> ftv A)" by (simp add: one_place_def)
    obtain h \<rho> where Hh: "H = Env h \<rho>" by (cases H)
    have "\<exists>x A. elookup H x = Some A \<and> u \<in> ftv A"
      using uH False Hh by (auto simp: ftv_env_iff)
    then obtain x Tx where x: "elookup H x = Some Tx" "u \<in> ftv Tx" by blast
    have "\<exists>y Ty. y \<noteq> x \<and> elookup H y = Some Ty \<and> u \<in> ftv Ty"
    proof (rule ccontr)
      assume none: "\<not> (\<exists>y Ty. y \<noteq> x \<and> elookup H y = Some Ty \<and> u \<in> ftv Ty)"
      have "\<exists>!x. \<exists>A. elookup H x = Some A \<and> u \<in> ftv A"
      proof (rule ex1I[of _ x])
        show "\<exists>A. elookup H x = Some A \<and> u \<in> ftv A" using x by blast
        fix y
        assume "\<exists>A. elookup H y = Some A \<and> u \<in> ftv A"
        with none show "y = x" by blast
      qed
      with nuniq show False by blast
    qed
    then obtain y Ty where yx: "y \<noteq> x" and y1: "elookup H y = Some Ty" and y2: "u \<in> ftv Ty" by blast
    show False using x(1) x(2) y1 y2 yx[symmetric] by (rule two)
  qed
qed

lemma closure_ssubst_mono:
  assumes \<theta>: "valid_subst \<theta>" and H: "valid_env H" and F': "\<And>v. v \<in> F \<Longrightarrow> ftv (vimg \<theta> v) \<subseteq> F'"
  shows "ssubst_env \<theta> (closure H F) \<preceq>\<^sub>e closure (esubst \<theta> H) F'"
  unfolding gen_inst_env_iff
proof
  let ?Q = "clos_vars H F"
  let ?H' = "esubst \<theta> H"
  fix E
  assume "E \<in> sinsts_env (closure ?H' F')"
  then obtain \<psi> where \<psi>: "valid_inst \<psi>" and E: "E = sinst_env \<psi> (closure ?H' F')"
    unfolding sinsts_env_def by blast
  let ?\<psi> = "srestrict \<psi> (clos_vars ?H' F')"
  have v\<psi>: "valid_subst ?\<psi>" using \<psi> by (rule valid_subst_srestrict_inst) simp
  let ?\<phi> = "\<theta> \<circ>\<^sub>s ?\<psi>"
  have v\<phi>: "valid_inst ?\<phi>" using valid_subst_inst[OF \<theta>] v\<psi> by (rule valid_inst_scomp)
  have "E = esubst ?\<psi> ?H'" using E by (simp only: sinst_env_closure)
  also have "\<dots> = esubst ?\<phi> H" by (simp add: esubst_scomp)
  also have "\<dots> = esubst (sover ?\<phi> ?Q \<theta>) H"
  proof (rule esubst_cong)
    show "sagree ?\<phi> (sover ?\<phi> ?Q \<theta>) (ftv_env H)"
      unfolding sagree_vimg
    proof
      fix u
      assume uH: "u \<in> ftv_env H"
      show "vimg ?\<phi> u = vimg (sover ?\<phi> ?Q \<theta>) u"
      proof (cases "u \<in> ?Q")
        case True
        then show ?thesis by (simp add: vimg_sover)
      next
        case False
        have "w \<notin> clos_vars ?H' F'" if "w \<in> ftv (vimg \<theta> u)" for w
          using \<theta> H uH False F' that by (rule not_clos_vars_esubst)
        then have "sdom ?\<psi> \<inter> ftv (vimg \<theta> u) = {}" by (auto simp: sdom_srestrict)
        then have "tsubst ?\<psi> (vimg \<theta> u) = vimg \<theta> u" by (rule tsubst_idle)
        then show ?thesis using False by (simp add: vimg_sover)
      qed
    qed
  qed
  also have "\<dots> = sinst_env ?\<phi> (ssubst_env \<theta> (closure H F))"
    by (simp add: closure_def sinst_env_ssubst_sgen)
  finally show "E \<in> sinsts_env (ssubst_env \<theta> (closure H F))"
    using v\<phi> unfolding sinsts_env_def by blast
qed

text \<open>For a valid scheme, the images of its free variables occur in the substituted scheme.\<close>

lemma Ftv_vimg_ssubst:
  "valid_subst \<theta> \<Longrightarrow> valid_sty \<sigma> \<Longrightarrow> v \<in> Ftv \<sigma> \<Longrightarrow> ftv (vimg \<theta> v) \<subseteq> Ftv (ssubst \<theta> \<sigma>)"
  and Ftv_vimg_ssubst_env:
  "valid_subst \<theta> \<Longrightarrow> valid_senv e \<Longrightarrow> v \<in> Ftv_env e \<Longrightarrow> ftv (vimg \<theta> v) \<subseteq> Ftv_env (ssubst_env \<theta> e)"
proof (induction \<sigma> and e)
  case (SFun s t)
  then show ?case by auto
next
  case (SE m t)
  let ?n = "fmmap (ssubst \<theta>) m ++\<^sub>f fmmap smono (ebinds (tsbinds \<theta> t))"
  have Fe: "Ftv_env (ssubst_env \<theta> (SE m t)) = stail_ftv (tstail \<theta> t) \<union> (\<Union>s \<in> fmran' ?n. Ftv s)" by simp
  from SE.prems(3) consider "v \<in> stail_ftv t" | x s where "fmlookup m x = Some s" "v \<in> Ftv s"
    by (auto simp: Ftv_env_iff)
  then show ?case
  proof cases
    case 1
    then obtain \<rho> where t: "t = TFree \<rho>" and v: "v = Inr \<rho>" by (cases t) auto
    show ?thesis
    proof
      fix w
      assume "w \<in> ftv (vimg \<theta> v)"
      then have "w \<in> ftv_env (snd \<theta> \<rho>)" using v by simp
      then consider "w = Inr (erow (snd \<theta> \<rho>))" | z B where "elookup (snd \<theta> \<rho>) z = Some B" "w \<in> ftv B"
        by (cases "snd \<theta> \<rho>") (auto simp: ftv_env_iff)
      then show "w \<in> Ftv_env (ssubst_env \<theta> (SE m t))"
      proof cases
        case 1
        then show ?thesis using t by simp
      next
        case (2 z B)
        have "z |\<in>| edom (snd \<theta> \<rho>)" using 2(1) elookup_None_iff[of "snd \<theta> \<rho>" z] by auto
        then have "fmlookup ?n z = Some (smono B)" using 2(1) t by simp
        then have "smono B \<in> fmran' ?n" by (rule fmran'I)
        then have "Ftv (smono B) \<subseteq> Ftv_env (ssubst_env \<theta> (SE m t))" unfolding Fe by blast
        then show ?thesis using 2(2) by (simp only: Ftv_smono) blast
      qed
    qed
  next
    case (2 x s)
    have s: "s \<in> fmran' m" using 2(1) by (rule fmran'I)
    have "valid_sty s" using SE.prems(2) 2(1) by auto
    then have sub: "ftv (vimg \<theta> v) \<subseteq> Ftv (ssubst \<theta> s)" using SE.IH[OF s SE.prems(1)] 2(2) by blast
    have "x |\<in>| pvar (strow t)" using SE.prems(2) 2(1) by (auto intro: fmdomI)
    then have "x |\<notin>| edom (tsbinds \<theta> t)"
      using valid_substD(3)[OF SE.prems(1)] by (cases t) auto
    then have "fmlookup ?n x = Some (ssubst \<theta> s)" using 2(1) by simp
    then have "ssubst \<theta> s \<in> fmran' ?n" by (rule fmran'I)
    then have "Ftv (ssubst \<theta> s) \<subseteq> Ftv_env (ssubst_env \<theta> (SE m t))" unfolding Fe by blast
    with sub show ?thesis by blast
  qed
qed auto

corollary closure_ssubst_mono_ctx:
  assumes \<theta>: "valid_subst \<theta>" and H: "valid_env H" and e: "valid_senv \<epsilon>"
  shows "ssubst_env \<theta> (closure H (Ftv_env \<epsilon>)) \<preceq>\<^sub>e closure (esubst \<theta> H) (Ftv_env (ssubst_env \<theta> \<epsilon>))"
  using \<theta> H by (rule closure_ssubst_mono) (rule Ftv_vimg_ssubst_env[OF \<theta> e])

text \<open>Note H18: after the variables quantified by the closure are renamed to fresh ones, the
  closure commutes with the substitution up to the equivalence of \<open>\<le>\<close>: \<open>\<forall>(H\<theta>', \<epsilon>\<theta>)\<close> and
  \<open>\<forall>(H, \<epsilon>)\<theta>\<close> have the same instances.  Here \<open>\<theta>'\<close> is \<open>[\<alpha>\<^sub>1 := \<beta>\<^sub>1, \<dots>]\<theta>\<close> for fresh \<open>\<beta>\<^sub>i\<close>: it
  agrees with \<open>\<theta>\<close> outside the quantified variables.\<close>

corollary closure_ren_equiv:
  assumes \<theta>: "valid_subst \<theta>" and H: "valid_env H" and e: "valid_senv \<epsilon>"
  obtains \<theta>' where "valid_subst \<theta>'"
    and "\<forall>v. v \<notin> clos_vars H (Ftv_env \<epsilon>) \<longrightarrow> vimg \<theta>' v = vimg \<theta> v"
    and "ssubst_env \<theta>' \<epsilon> = ssubst_env \<theta> \<epsilon>"
    and "sinsts_env (closure (esubst \<theta>' H) (Ftv_env (ssubst_env \<theta> \<epsilon>))) =
      sinsts_env (ssubst_env \<theta> (closure H (Ftv_env \<epsilon>)))"
proof -
  let ?Q = "clos_vars H (Ftv_env \<epsilon>)"
  obtain \<theta>' where v': "valid_subst \<theta>'" and agree: "\<forall>v. v \<notin> ?Q \<longrightarrow> vimg \<theta>' v = vimg \<theta> v"
    and le: "closure (esubst \<theta>' H) (Ftv_env (ssubst_env \<theta> \<epsilon>)) \<preceq>\<^sub>e ssubst_env \<theta> (closure H (Ftv_env \<epsilon>))"
    by (rule closure_ren_le[OF \<theta> H finite_Ftv_env])
  have e_eq: "ssubst_env \<theta>' \<epsilon> = ssubst_env \<theta> \<epsilon>"
  proof (rule ssubst_env_cong)
    show "sagree \<theta>' \<theta> (Ftv_env \<epsilon>)"
      unfolding sagree_vimg using agree by (auto simp: clos_vars_def)
  qed
  have c_eq: "ssubst_env \<theta>' (closure H (Ftv_env \<epsilon>)) = ssubst_env \<theta> (closure H (Ftv_env \<epsilon>))"
  proof (rule ssubst_env_cong)
    show "sagree \<theta>' \<theta> (Ftv_env (closure H (Ftv_env \<epsilon>)))"
      unfolding sagree_vimg Ftv_closure using agree by auto
  qed
  have "ssubst_env \<theta>' (closure H (Ftv_env \<epsilon>)) \<preceq>\<^sub>e closure (esubst \<theta>' H) (Ftv_env (ssubst_env \<theta>' \<epsilon>))"
    using v' H e by (rule closure_ssubst_mono_ctx)
  then have ge: "ssubst_env \<theta> (closure H (Ftv_env \<epsilon>)) \<preceq>\<^sub>e closure (esubst \<theta>' H) (Ftv_env (ssubst_env \<theta> \<epsilon>))"
    by (simp only: e_eq c_eq)
  have "sinsts_env (closure (esubst \<theta>' H) (Ftv_env (ssubst_env \<theta> \<epsilon>))) =
      sinsts_env (ssubst_env \<theta> (closure H (Ftv_env \<epsilon>)))"
    using le ge by (auto simp: gen_inst_env_iff)
  with v' agree e_eq show ?thesis by (rule that)
qed

theorem Lemma_8: "\<epsilon> \<triangleright> M : A \<Longrightarrow> valid_subst \<theta> \<Longrightarrow> ssubst_env \<theta> \<epsilon> \<triangleright> M : tsubst \<theta> A"
proof (induction arbitrary: \<theta> rule: sdtyping.induct)
  case (Var \<epsilon> \<phi> x A)
  have v: "valid_senv (ssubst_env \<theta> \<epsilon>)" using Var.prems Var.hyps(1) by (rule valid_ssubst_env)
  have to: "tail_only (ssubst_env \<theta> \<epsilon>)" using Var.hyps(2) by (rule tail_only_ssubst)
  have vi: "valid_inst (\<phi> \<circ>\<^sub>s \<theta>)" using Var.hyps(3) Var.prems by (rule valid_inst_scomp)
  have vE: "valid_env (sinst_env \<phi> \<epsilon>)" using Var.hyps(1,3) by (rule valid_sinst_env)
  have "elookup (sinst_env (\<phi> \<circ>\<^sub>s \<theta>) (ssubst_env \<theta> \<epsilon>)) x = Some (tsubst \<theta> A)"
    unfolding sinst_env_ssubst using Var.prems vE Var.hyps(4) by (rule elookup_esubst_valid)
  with v to vi show ?case by (rule sdtyping.Var)
next
  case (Lam x A m t M B c)
  have vP: "valid_senv (SE (fmupd x (smono A) m) t)"
    using sdtyping_valid[OF Lam.hyps(1)] by simp
  then have px: "x |\<in>| pvar (strow t)" by auto
  have xn: "x |\<notin>| edom (tsbinds \<theta> t)"
  proof (cases t)
    case (TFree \<rho>)
    have "edom (snd \<theta> \<rho>) |\<inter>| pvar \<rho> = {||}" using Lam.prems by (rule valid_substD)
    with px TFree show ?thesis by auto
  qed simp
  let ?m = "fmmap (ssubst \<theta>) m ++\<^sub>f fmmap smono (ebinds (tsbinds \<theta> t))"
  have eq: "ssubst_env \<theta> (SE (fmupd x s m) t) = SE (fmupd x (ssubst \<theta> s) ?m) (tstail \<theta> t)" for s
    using xn by (simp add: fmmap_fmupd fmupd_fmadd_notin)
  have "ssubst_env \<theta> (SE (fmupd x (smono A) m) t) \<triangleright> M : tsubst \<theta> B"
    using Lam.prems by (rule Lam.IH)
  then have "SE (fmupd x (smono (tsubst \<theta> A)) ?m) (tstail \<theta> t) \<triangleright> M : tsubst \<theta> B"
    by (simp only: eq ssubst_smono)
  moreover have "valid_sty (ssubst \<theta> c)" using Lam.prems Lam.hyps(2) by (rule valid_ssubst)
  moreover have "tail_only (SE (fmupd x (ssubst \<theta> c) ?m) (tstail \<theta> t))"
    using tail_only_ssubst[OF Lam.hyps(3), of \<theta>] by (simp only: eq)
  ultimately have "SE (fmupd x (ssubst \<theta> c) ?m) (tstail \<theta> t) \<triangleright> Lam x M : tsubst \<theta> A \<rightarrow> tsubst \<theta> B"
    by (rule sdtyping.Lam)
  then show ?case by (simp only: eq tsubst.simps)
next
  case (LamU x A m \<rho>' M B \<rho>)
  have eq: "ssubst_env \<theta> (SE n (TBnd r)) = SE (fmmap (ssubst \<theta>) n) (TBnd r)" for n r
    by simp
  have "ssubst_env \<theta> (SE (fmupd x (smono A) m) (TBnd \<rho>')) \<triangleright> M : tsubst \<theta> B"
    using LamU.prems by (rule LamU.IH)
  then have P: "SE (fmupd x (smono (tsubst \<theta> A)) (fmmap (ssubst \<theta>) m)) (TBnd \<rho>') \<triangleright> M : tsubst \<theta> B"
    by (simp only: eq fmmap_fmupd ssubst_smono)
  have xm: "x |\<notin>| fmdom (fmmap (ssubst \<theta>) m)" using LamU.hyps(2) by simp
  have new: "Inr \<rho>' \<notin> Btv_env (SE (fmmap (ssubst \<theta>) m) (TBnd \<rho>))"
    using LamU.hyps(5) Btv_env_ssubst_subset[of \<theta> "SE m (TBnd \<rho>)"] by (auto simp only: eq)
  have to: "tail_only (SE (fmmap (ssubst \<theta>) m) (TBnd \<rho>))"
    using tail_only_ssubst[OF LamU.hyps(6), of \<theta>] by (simp only: eq)
  from P xm LamU.hyps(3) LamU.hyps(4) new to
  have "SE (fmmap (ssubst \<theta>) m) (TBnd \<rho>) \<triangleright> Lam x M : tsubst \<theta> A \<rightarrow> tsubst \<theta> B"
    by (rule sdtyping.LamU)
  then show ?case by (simp only: eq tsubst.simps)
next
  case (App \<epsilon> M A B N)
  have "ssubst_env \<theta> \<epsilon> \<triangleright> M : tsubst \<theta> (A \<rightarrow> B)" using App.prems by (rule App.IH(1))
  then have "ssubst_env \<theta> \<epsilon> \<triangleright> M : tsubst \<theta> A \<rightarrow> tsubst \<theta> B" by simp
  moreover have "ssubst_env \<theta> \<epsilon> \<triangleright> N : tsubst \<theta> A" using App.prems by (rule App.IH(2))
  ultimately show ?case by (rule sdtyping.App)
next
  case (Id \<epsilon> \<phi>)
  have "ssubst_env \<theta> \<epsilon> \<triangleright> Id : TEnv (sinst_env (\<phi> \<circ>\<^sub>s \<theta>) (ssubst_env \<theta> \<epsilon>))"
  proof (rule sdtyping.Id)
    show "valid_senv (ssubst_env \<theta> \<epsilon>)" using Id.prems Id.hyps(1) by (rule valid_ssubst_env)
    show "tail_only (ssubst_env \<theta> \<epsilon>)" using Id.hyps(2) by (rule tail_only_ssubst)
    show "valid_inst (\<phi> \<circ>\<^sub>s \<theta>)" using Id.hyps(3) Id.prems by (rule valid_inst_scomp)
  qed
  then show ?case by (simp add: sinst_env_ssubst)
next
  case (Extn \<epsilon> M A N x C H)
  have "valid_ty (TEnv (\<lbrace>x : C\<rbrace> H))"
    using sdtyping_valid[OF Extn.hyps(2)] by simp
  then have px: "x |\<in>| pvar (erow H)"
    using Extn.hyps(3) by (simp add: valid_env_ext)
  have "ssubst_env \<theta> \<epsilon> \<triangleright> N : tsubst \<theta> (TEnv (\<lbrace>x : C\<rbrace> H))"
    using Extn.prems by (rule Extn.IH(2))
  then have N: "ssubst_env \<theta> \<epsilon> \<triangleright> N : TEnv (\<lbrace>x : tsubst \<theta> C\<rbrace> esubst \<theta> H)"
    using esubst_ext[OF Extn.prems px] by simp
  have xn: "x |\<notin>| edom (esubst \<theta> H)"
    using Extn.hyps(3) valid_substD(3)[OF Extn.prems, of "erow H"] px by (auto simp: edom_esubst)
  have M: "ssubst_env \<theta> \<epsilon> \<triangleright> M : tsubst \<theta> A"
    using Extn.prems by (rule Extn.IH(1))
  from M N xn have "ssubst_env \<theta> \<epsilon> \<triangleright> Extn M x N : TEnv (\<lbrace>x : tsubst \<theta> A\<rbrace> esubst \<theta> H)"
    by (rule sdtyping.Extn)
  then show ?case using esubst_ext[OF Extn.prems px] by simp
next
  case (Comp \<epsilon> N H M A)
  have H: "valid_env H"
    using sdtyping_valid[OF Comp.hyps(1)] by simp
  obtain \<theta>' where v': "valid_subst \<theta>'" and agree: "ssubst_env \<theta>' \<epsilon> = ssubst_env \<theta> \<epsilon>"
    and le: "closure (esubst \<theta>' H) (Ftv_env (ssubst_env \<theta> \<epsilon>)) \<preceq>\<^sub>e ssubst_env \<theta> (closure H (Ftv_env \<epsilon>))"
    by (rule Lemma_8_Comp_le[OF Comp.prems H])
  have "ssubst_env \<theta>' \<epsilon> \<triangleright> N : tsubst \<theta>' (TEnv H)"
    using v' by (rule Comp.IH(1))
  then have N: "ssubst_env \<theta> \<epsilon> \<triangleright> N : TEnv (esubst \<theta>' H)"
    using agree by simp
  have "ssubst_env \<theta> (closure H (Ftv_env \<epsilon>)) \<triangleright> M : tsubst \<theta> A"
    using Comp.prems by (rule Comp.IH(2))
  then have "closure (esubst \<theta>' H) (Ftv_env (ssubst_env \<theta> \<epsilon>)) \<triangleright> M : tsubst \<theta> A"
  proof (rule Lemma_3[OF _ le])
    show "valid_senv (closure (esubst \<theta>' H) (Ftv_env (ssubst_env \<theta> \<epsilon>)))"
      using valid_esubst[OF v' H] by simp
    show "tail_only (closure (esubst \<theta>' H) (Ftv_env (ssubst_env \<theta> \<epsilon>)))"
      by (rule tail_only_closure)
  qed
  with N show ?case by (rule sdtyping.Comp)
qed


subsection \<open>Lemma 6\<close>

subsubsection \<open>The instances of collect\<close>

text \<open>An instance of an environment polytype is an instance of its bindings followed by an
  instance \<open>E'\<close> of its tail (for a free tail \<open>\<rho>\<close>, \<open>E' = {}\<rho>\<close>).\<close>

lemma epinsts_E:
  assumes "E \<in> epinsts (EP m T)"
  obtains E' where "E \<in> epinsts_free (m ++\<^sub>f fmmap smono (ebinds E')) (erow E')"
    and "tail_inst_ok (eptpvar T) E'" and "\<And>\<rho>. T = PFree \<rho> \<Longrightarrow> E' = Env fmempty \<rho>"
proof (cases T)
  case (PFree \<rho>)
  show ?thesis
  proof (rule that[of "Env fmempty \<rho>"])
    show "E \<in> epinsts_free (m ++\<^sub>f fmmap smono (ebinds (Env fmempty \<rho>))) (erow (Env fmempty \<rho>))"
      using assms PFree by simp
    show "tail_inst_ok (eptpvar T) (Env fmempty \<rho>)" using PFree by (simp add: tail_inst_ok_def)
    show "Env fmempty \<rho> = Env fmempty \<rho>'" if "T = PFree \<rho>'" for \<rho>' using that PFree by simp
  qed
next
  case (PAll X)
  have "E \<in> epinsts (EP m (PAll X))" using assms PAll by simp
  then obtain E' where t: "tail_inst_ok X E'"
    and E: "E \<in> epinsts_free (m ++\<^sub>f fmmap smono (ebinds E')) (erow E')"
    by (rule epinsts_PAll_E)
  show ?thesis
  proof (rule that[of E'])
    show "E \<in> epinsts_free (m ++\<^sub>f fmmap smono (ebinds E')) (erow E')" by (rule E)
    show "tail_inst_ok (eptpvar T) E'" using t PAll by simp
    show "E' = Env fmempty \<rho>" if "T = PFree \<rho>" for \<rho> using that PAll by simp
  qed
qed

lemma epinsts_I:
  assumes "E \<in> epinsts_free (m ++\<^sub>f fmmap smono (ebinds E')) (erow E')"
    and "tail_inst_ok (eptpvar T) E'" and "\<And>\<rho>. T = PFree \<rho> \<Longrightarrow> E' = Env fmempty \<rho>"
  shows "E \<in> epinsts (EP m T)"
proof (cases T)
  case (PFree \<rho>)
  then show ?thesis using assms by simp
next
  case (PAll X)
  then show ?thesis using assms by (auto intro: epinsts_PAll_I)
qed

text \<open>For an instance of a free-tail environment polytype, a valid instantiation of the scheme
  of each binding that gives its type (by choice).\<close>

lemma epinsts_free_choice:
  assumes E: "E \<in> epinsts_free m \<rho>"
  obtains \<phi>s where "\<And>x. valid_inst (\<phi>s x)"
    and "\<And>x \<sigma>. fmlookup m x = Some \<sigma> \<Longrightarrow> elookup E x = Some (sinst (\<phi>s x) \<sigma>)"
proof -
  have "\<exists>\<psi>. valid_inst \<psi> \<and> (\<forall>\<sigma>. fmlookup m x = Some \<sigma> \<longrightarrow> elookup E x = Some (sinst \<psi> \<sigma>))" for x
  proof (cases "fmlookup m x")
    case None
    then show ?thesis by (intro exI[of _ id_subst]) simp
  next
    case (Some \<sigma>)
    with E obtain A where A: "elookup E x = Some A" "A \<in> sinsts \<sigma>"
      unfolding epinsts_free_def by blast
    then obtain \<psi> where \<psi>: "valid_inst \<psi>" "A = sinst \<psi> \<sigma>"
      unfolding sinsts_def by blast
    show ?thesis
    proof (rule exI[of _ \<psi>], intro conjI allI impI)
      show "valid_inst \<psi>" by (rule \<psi>(1))
      fix \<sigma>'
      assume "fmlookup m x = Some \<sigma>'"
      then show "elookup E x = Some (sinst \<psi> \<sigma>')" using Some A(1) \<psi>(2) by simp
    qed
  qed
  then have "\<forall>x. \<exists>\<psi>. valid_inst \<psi> \<and> (\<forall>\<sigma>. fmlookup m x = Some \<sigma> \<longrightarrow> elookup E x = Some (sinst \<psi> \<sigma>))"
    by blast
  from choice[OF this] obtain \<phi>s where \<phi>s: "\<forall>x. valid_inst (\<phi>s x) \<and>
      (\<forall>\<sigma>. fmlookup m x = Some \<sigma> \<longrightarrow> elookup E x = Some (sinst (\<phi>s x) \<sigma>))"
    by blast
  show ?thesis
  proof (rule that)
    show "valid_inst (\<phi>s x)" for x using \<phi>s by blast
    show "elookup E x = Some (sinst (\<phi>s x) \<sigma>)" if "fmlookup m x = Some \<sigma>" for x \<sigma>
      using \<phi>s that by blast
  qed
qed

text \<open>The instance of \<open>collect(\<Gamma>)\<close> by an instantiation: the scheme of each binding is instantiated
  by the instantiation read through the renaming of its bound variables.\<close>

lemma sinst_env_collect:
  "sinst_env \<phi> (qcollect (EP m T)) =
    Env (fmmap_keys (\<lambda>x \<sigma>. sinst (sren \<phi> (\<lambda>i. prod_encode (x, i)) (collect_ren x)) \<sigma>) m ++\<^sub>f
      ebinds (tinst \<phi> (collect_tail T))) (erow (tinst \<phi> (collect_tail T)))"
proof -
  have "fmmap (sinst \<phi>) (fmmap_keys (\<lambda>x \<sigma>. srename (\<lambda>i. prod_encode (x, i)) (collect_ren x) \<sigma>) m) =
      fmmap_keys (\<lambda>x \<sigma>. sinst (sren \<phi> (\<lambda>i. prod_encode (x, i)) (collect_ren x)) \<sigma>) m"
    by (rule fmap_ext) (simp add: sinst_srename option.map_comp o_def)
  then show ?thesis by simp
qed

text \<open>An instantiation of \<open>collect(\<Gamma>)\<close> from instantiations \<open>\<phi>s x\<close> of the bindings and an
  instance \<open>E'\<close> of the quantified tail \<open>EVar X 0\<close>.\<close>

definition collect_inst :: "(var \<Rightarrow> subst) \<Rightarrow> envty \<Rightarrow> var fset \<Rightarrow> subst" where
  "collect_inst \<phi>s E' X = (\<lambda>k. case prod_decode k of (x, i) \<Rightarrow> fst (\<phi>s x) i,
     \<lambda>r. if r = EVar X 0 then E' else (case r of EVar Y n \<Rightarrow> (case prod_decode n of (a, b) \<Rightarrow>
       if a = 0 then Env fmempty r else snd (\<phi>s (a - 1)) (EVar Y b))))"

lemma sren_collect_inst: "sren (collect_inst \<phi>s E' X) (\<lambda>i. prod_encode (x, i)) (collect_ren x) = \<phi>s x"
proof (rule subst_eqI)
  fix v
  show "vimg (sren (collect_inst \<phi>s E' X) (\<lambda>i. prod_encode (x, i)) (collect_ren x)) v = vimg (\<phi>s x) v"
  proof (cases v)
    case (Inl i)
    then show ?thesis by (simp add: collect_inst_def)
  next
    case (Inr \<rho>)
    obtain Y b where \<rho>: "\<rho> = EVar Y b" by (cases \<rho>)
    show ?thesis using Inr \<rho> by (simp add: collect_inst_def collect_ren_def prod_encode_Suc_nonzero)
  qed
qed

lemma snd_collect_inst_tail [simp]: "snd (collect_inst \<phi>s E' X) (EVar X 0) = E'"
  by (simp add: collect_inst_def)

lemma valid_collect_inst:
  assumes \<phi>s: "\<And>x. valid_inst (\<phi>s x)" and t: "tail_inst_ok X E'"
  shows "valid_inst (collect_inst \<phi>s E' X)"
proof -
  have "valid_ty (fst (collect_inst \<phi>s E' X) k)" for k
    using \<phi>s by (simp add: collect_inst_def valid_instD split: prod.split)
  moreover have "valid_env (snd (collect_inst \<phi>s E' X) r) \<and> edom (snd (collect_inst \<phi>s E' X) r) |\<inter>| pvar r = {||} \<and>
      pvar r |\<subseteq>| pvar (erow (snd (collect_inst \<phi>s E' X) r))" for r
  proof (cases "r = EVar X 0")
    case True
    then show ?thesis using t by (simp add: tail_inst_ok_def)
  next
    case False
    obtain Y n where r: "r = EVar Y n" by (cases r)
    obtain a b where ab: "prod_decode n = (a, b)" by (cases "prod_decode n")
    have s0: "snd (collect_inst \<phi>s E' X) r = (if a = 0 then Env fmempty r else snd (\<phi>s (a - 1)) (EVar Y b))"
    proof -
      have "snd (collect_inst \<phi>s E' X) r = (case r of EVar Y n \<Rightarrow> (case prod_decode n of (a, b) \<Rightarrow>
          if a = 0 then Env fmempty r else snd (\<phi>s (a - 1)) (EVar Y b)))"
        using False by (simp add: collect_inst_def)
      then show ?thesis using r ab by simp
    qed
    show ?thesis
    proof (cases "a = 0")
      case True
      then show ?thesis using s0 by simp
    next
      case a: False
      have s: "snd (collect_inst \<phi>s E' X) r = snd (\<phi>s (a - 1)) (EVar Y b)"
        using s0 a by simp
      have "valid_env (snd (\<phi>s (a - 1)) (EVar Y b))"
        "edom (snd (\<phi>s (a - 1)) (EVar Y b)) |\<inter>| pvar (EVar Y b) = {||}"
        "pvar (EVar Y b) |\<subseteq>| pvar (erow (snd (\<phi>s (a - 1)) (EVar Y b)))"
        using \<phi>s[of "a - 1"] by (rule valid_instD)+
      then show ?thesis using s r by simp
    qed
  qed
  ultimately show ?thesis by (simp add: valid_inst_def)
qed

lemma sinst_env_collect_inst:
  "sinst_env (collect_inst \<phi>s E' X) (qcollect (EP m T)) =
    Env (fmmap_keys (\<lambda>x \<sigma>. sinst (\<phi>s x) \<sigma>) m ++\<^sub>f ebinds (tinst (collect_inst \<phi>s E' X) (collect_tail T)))
      (erow (tinst (collect_inst \<phi>s E' X) (collect_tail T)))"
  by (simp only: sinst_env_collect sren_collect_inst)

theorem sinsts_env_collect: "sinsts_env (qcollect \<Gamma>) = epinsts \<Gamma>"
proof -
  obtain m T where \<Gamma>: "\<Gamma> = EP m T" by (cases \<Gamma>)
  show ?thesis
  proof
    show "sinsts_env (qcollect \<Gamma>) \<subseteq> epinsts \<Gamma>"
    proof
      fix E
      assume "E \<in> sinsts_env (qcollect \<Gamma>)"
      then obtain \<phi> where \<phi>: "valid_inst \<phi>" and E: "E = sinst_env \<phi> (qcollect \<Gamma>)"
        unfolding sinsts_env_def by blast
      let ?\<psi> = "\<lambda>x. sren \<phi> (\<lambda>i. prod_encode (x, i)) (collect_ren x)"
      have v\<psi>: "valid_inst (?\<psi> x)" for x using \<phi> by (rule valid_sren) simp
      let ?m = "fmmap_keys (\<lambda>x \<sigma>. sinst (?\<psi> x) \<sigma>) m"
      let ?E' = "tinst \<phi> (collect_tail T)"
      have E_eq: "E = Env (?m ++\<^sub>f ebinds ?E') (erow ?E')" using E \<Gamma> by (simp only: sinst_env_collect)
      have t: "tail_inst_ok (eptpvar T) ?E'"
      proof (cases T)
        case (PFree \<rho>)
        then show ?thesis by (simp add: tail_inst_ok_def)
      next
        case (PAll Z)
        have "valid_env (snd \<phi> (EVar Z 0))" "edom (snd \<phi> (EVar Z 0)) |\<inter>| pvar (EVar Z 0) = {||}"
          "pvar (EVar Z 0) |\<subseteq>| pvar (erow (snd \<phi> (EVar Z 0)))"
          using \<phi> by (rule valid_instD)+
        then show ?thesis using PAll by (simp add: tail_inst_ok_def)
      qed
      have f: "?E' = Env fmempty \<rho>" if "T = PFree \<rho>" for \<rho> using that by simp
      have "E \<in> epinsts_free (m ++\<^sub>f fmmap smono (ebinds ?E')) (erow ?E')"
        unfolding epinsts_free_def
      proof (intro CollectI conjI allI impI)
        show "erow E = erow ?E'" using E_eq by simp
        show "edom E = fmdom (m ++\<^sub>f fmmap smono (ebinds ?E'))" using E_eq by simp
        fix y \<sigma>
        assume y: "fmlookup (m ++\<^sub>f fmmap smono (ebinds ?E')) y = Some \<sigma>"
        show "\<exists>A. elookup E y = Some A \<and> A \<in> sinsts \<sigma>"
        proof (cases "y |\<in>| edom ?E'")
          case True
          with y obtain C where "elookup ?E' y = Some C" "\<sigma> = smono C" by auto
          then show ?thesis using True E_eq by simp
        next
          case False
          with y have my: "fmlookup m y = Some \<sigma>" by simp
          then have "elookup E y = Some (sinst (?\<psi> y) \<sigma>)" using False E_eq by simp
          moreover have "sinst (?\<psi> y) \<sigma> \<in> sinsts \<sigma>" using v\<psi> by (rule sinst_in_sinsts)
          ultimately show ?thesis by blast
        qed
      qed
      then have "E \<in> epinsts (EP m T)" using t f by (rule epinsts_I)
      then show "E \<in> epinsts \<Gamma>" using \<Gamma> by simp
    qed
    show "epinsts \<Gamma> \<subseteq> sinsts_env (qcollect \<Gamma>)"
    proof
      fix E
      assume "E \<in> epinsts \<Gamma>"
      then have "E \<in> epinsts (EP m T)" using \<Gamma> by simp
      then obtain E' where E: "E \<in> epinsts_free (m ++\<^sub>f fmmap smono (ebinds E')) (erow E')"
        and t: "tail_inst_ok (eptpvar T) E'" and f: "\<And>\<rho>. T = PFree \<rho> \<Longrightarrow> E' = Env fmempty \<rho>"
        by (rule epinsts_E) blast
      obtain \<phi>s where \<phi>s: "\<And>x. valid_inst (\<phi>s x)"
        and lk: "\<And>x \<sigma>. fmlookup (m ++\<^sub>f fmmap smono (ebinds E')) x = Some \<sigma> \<Longrightarrow>
          elookup E x = Some (sinst (\<phi>s x) \<sigma>)"
        using E by (rule epinsts_free_choice) blast
      define X where "X = eptpvar T"
      let ?\<phi> = "collect_inst \<phi>s E' X"
      have v\<phi>: "valid_inst ?\<phi>" by (rule valid_collect_inst[OF \<phi>s]) (simp add: X_def t)
      have tl: "tinst ?\<phi> (collect_tail T) = E'"
      proof (cases T)
        case (PFree \<rho>)
        then show ?thesis using f by simp
      next
        case (PAll Y)
        then show ?thesis by (simp add: X_def)
      qed
      have "sinst_env ?\<phi> (qcollect \<Gamma>) = E"
      proof (rule env_eqI)
        show "erow (sinst_env ?\<phi> (qcollect \<Gamma>)) = erow E"
          using E \<Gamma> tl by (simp add: sinst_env_collect_inst epinsts_free_def)
        fix y
        show "elookup (sinst_env ?\<phi> (qcollect \<Gamma>)) y = elookup E y"
        proof (cases "y |\<in>| edom E'")
          case True
          then obtain C where C: "elookup E' y = Some C"
            by (cases "elookup E' y") (simp_all add: elookup_None_iff)
          then have "fmlookup (m ++\<^sub>f fmmap smono (ebinds E')) y = Some (smono C)" using True by simp
          then have "elookup E y = Some C" using lk by fastforce
          then show ?thesis using True C \<Gamma> tl by (simp add: sinst_env_collect_inst)
        next
          case False
          show ?thesis
          proof (cases "fmlookup m y")
            case None
            then have "y |\<notin>| edom E" using E False by (auto simp: epinsts_free_def fmdom_notI)
            then have "elookup E y = None" by (simp add: elookup_None_iff)
            then show ?thesis using None False \<Gamma> tl by (simp add: sinst_srename sren_collect_inst)
          next
            case (Some \<sigma>)
            then have "elookup E y = Some (sinst (\<phi>s y) \<sigma>)" using lk[of y \<sigma>] False by simp
            then show ?thesis using Some False \<Gamma> tl by (simp add: sinst_srename sren_collect_inst)
          qed
        qed
      qed
      with v\<phi> show "E \<in> sinsts_env (qcollect \<Gamma>)" unfolding sinsts_env_def by blast
    qed
  qed
qed

subsubsection \<open>Instances of an extended environment polytype\<close>

lemma epinsts_free_upd_iff:
  assumes x: "x |\<notin>| fmdom m"
  shows "E \<in> epinsts_free (fmupd x \<sigma> m) \<rho> \<longleftrightarrow>
    (\<exists>A E'. E = \<lbrace>x : A\<rbrace> E' \<and> x |\<notin>| edom E' \<and> A \<in> sinsts \<sigma> \<and> E' \<in> epinsts_free m \<rho>)"
proof
  assume E: "E \<in> epinsts_free (fmupd x \<sigma> m) \<rho>"
  then obtain A where A: "elookup E x = Some A" "A \<in> sinsts \<sigma>"
    unfolding epinsts_free_def by fastforce
  let ?E' = "env_drop x E"
  have eq: "E = \<lbrace>x : A\<rbrace> ?E'" using A(1) by (simp add: env_ext_drop)
  have "?E' \<in> epinsts_free m \<rho>"
    unfolding epinsts_free_def
  proof (intro CollectI conjI allI impI)
    show "erow ?E' = \<rho>" using E by (simp add: epinsts_free_def)
    show "edom ?E' = fmdom m" using E x by (auto simp: epinsts_free_def)
    fix y \<tau>
    assume y: "fmlookup m y = Some \<tau>"
    then have yx: "y \<noteq> x" using x by (auto dest: fmdomI)
    with y have "fmlookup (fmupd x \<sigma> m) y = Some \<tau>" by simp
    with E obtain A' where "elookup E y = Some A'" "A' \<in> sinsts \<tau>"
      unfolding epinsts_free_def by blast
    with yx show "\<exists>A. elookup ?E' y = Some A \<and> A \<in> sinsts \<tau>" by simp
  qed
  moreover have "x |\<notin>| edom ?E'" by simp
  ultimately show "\<exists>A E'. E = \<lbrace>x : A\<rbrace> E' \<and> x |\<notin>| edom E' \<and> A \<in> sinsts \<sigma> \<and> E' \<in> epinsts_free m \<rho>"
    using eq A(2) by blast
next
  assume "\<exists>A E'. E = \<lbrace>x : A\<rbrace> E' \<and> x |\<notin>| edom E' \<and> A \<in> sinsts \<sigma> \<and> E' \<in> epinsts_free m \<rho>"
  then obtain A E' where E: "E = \<lbrace>x : A\<rbrace> E'" and xE': "x |\<notin>| edom E'"
    and A: "A \<in> sinsts \<sigma>" and E': "E' \<in> epinsts_free m \<rho>"
    by blast
  show "E \<in> epinsts_free (fmupd x \<sigma> m) \<rho>"
    unfolding epinsts_free_def
  proof (intro CollectI conjI allI impI)
    show "erow E = \<rho>" and "edom E = fmdom (fmupd x \<sigma> m)"
      using E E' by (simp_all add: epinsts_free_def)
    fix y \<tau>
    assume y: "fmlookup (fmupd x \<sigma> m) y = Some \<tau>"
    show "\<exists>A. elookup E y = Some A \<and> A \<in> sinsts \<tau>"
    proof (cases "y = x")
      case True
      with y E A show ?thesis by simp
    next
      case False
      with y have "fmlookup m y = Some \<tau>" by simp
      with E' obtain A' where "elookup E' y = Some A'" "A' \<in> sinsts \<tau>"
        unfolding epinsts_free_def by blast
      with False E show ?thesis by simp
    qed
  qed
qed

text \<open>A variable that is not bound and is prohibited by the tail is not bound in any instance,
  since an instance of a quantified tail binds no prohibited variable.\<close>

lemma epinsts_edom_notin:
  assumes E: "E \<in> epinsts \<Gamma>" and x: "x |\<notin>| epdom \<Gamma>" and px: "x |\<in>| eptpvar (eptl \<Gamma>)"
  shows "x |\<notin>| edom E"
proof -
  obtain m T where \<Gamma>: "\<Gamma> = EP m T" by (cases \<Gamma>)
  have "E \<in> epinsts (EP m T)" using E \<Gamma> by simp
  then obtain E' where E': "E \<in> epinsts_free (m ++\<^sub>f fmmap smono (ebinds E')) (erow E')"
    and t: "tail_inst_ok (eptpvar T) E'"
    by (rule epinsts_E) blast
  have "x |\<notin>| edom E'" using t px \<Gamma> by (auto simp: tail_inst_ok_def)
  with E' x \<Gamma> show ?thesis by (auto simp: epinsts_free_def)
qed

lemma epinsts_ext:
  assumes x: "x |\<notin>| epdom \<Gamma>" and px: "x |\<in>| eptpvar (eptl \<Gamma>)"
  shows "E \<in> epinsts (\<lblot>x : \<sigma>\<rblot> \<Gamma>) \<longleftrightarrow>
    (\<exists>A E'. E = \<lbrace>x : A\<rbrace> E' \<and> x |\<notin>| edom E' \<and> A \<in> sinsts \<sigma> \<and> E' \<in> epinsts \<Gamma>)"
proof -
  obtain m T where \<Gamma>: "\<Gamma> = EP m T" by (cases \<Gamma>)
  have xm: "x |\<notin>| fmdom m" using x \<Gamma> by simp
  have key: "x |\<notin>| edom E0" if "tail_inst_ok (eptpvar T) E0" for E0
    using that px \<Gamma> by (auto simp: tail_inst_ok_def)
  have upd: "fmupd x \<sigma> m ++\<^sub>f fmmap smono (ebinds E0) = fmupd x \<sigma> (m ++\<^sub>f fmmap smono (ebinds E0))"
    if "x |\<notin>| edom E0" for E0
    using that by (simp add: fmupd_fmadd_notin)
  show ?thesis
  proof
    assume "E \<in> epinsts (\<lblot>x : \<sigma>\<rblot> \<Gamma>)"
    then have "E \<in> epinsts (EP (fmupd x \<sigma> m) T)" using \<Gamma> by simp
    then obtain E0 where E: "E \<in> epinsts_free (fmupd x \<sigma> m ++\<^sub>f fmmap smono (ebinds E0)) (erow E0)"
      and t: "tail_inst_ok (eptpvar T) E0" and f: "\<And>\<rho>. T = PFree \<rho> \<Longrightarrow> E0 = Env fmempty \<rho>"
      by (rule epinsts_E) blast
    have x0: "x |\<notin>| edom E0" using t by (rule key)
    have xm0: "x |\<notin>| fmdom (m ++\<^sub>f fmmap smono (ebinds E0))" using xm x0 by simp
    from E have "E \<in> epinsts_free (fmupd x \<sigma> (m ++\<^sub>f fmmap smono (ebinds E0))) (erow E0)"
      by (simp only: upd[OF x0])
    then obtain A E' where "E = \<lbrace>x : A\<rbrace> E'" "x |\<notin>| edom E'" "A \<in> sinsts \<sigma>"
      and E': "E' \<in> epinsts_free (m ++\<^sub>f fmmap smono (ebinds E0)) (erow E0)"
      using epinsts_free_upd_iff[OF xm0] by blast
    moreover have "E' \<in> epinsts \<Gamma>"
    proof -
      have "E' \<in> epinsts (EP m T)" using E' t f by (rule epinsts_I)
      then show ?thesis using \<Gamma> by simp
    qed
    ultimately show "\<exists>A E'. E = \<lbrace>x : A\<rbrace> E' \<and> x |\<notin>| edom E' \<and> A \<in> sinsts \<sigma> \<and> E' \<in> epinsts \<Gamma>"
      by blast
  next
    assume "\<exists>A E'. E = \<lbrace>x : A\<rbrace> E' \<and> x |\<notin>| edom E' \<and> A \<in> sinsts \<sigma> \<and> E' \<in> epinsts \<Gamma>"
    then obtain A E' where E: "E = \<lbrace>x : A\<rbrace> E'" and xE': "x |\<notin>| edom E'"
      and A: "A \<in> sinsts \<sigma>" and E': "E' \<in> epinsts \<Gamma>"
      by blast
    have "E' \<in> epinsts (EP m T)" using E' \<Gamma> by simp
    then obtain E0 where E0: "E' \<in> epinsts_free (m ++\<^sub>f fmmap smono (ebinds E0)) (erow E0)"
      and t: "tail_inst_ok (eptpvar T) E0" and f: "\<And>\<rho>. T = PFree \<rho> \<Longrightarrow> E0 = Env fmempty \<rho>"
      by (rule epinsts_E) blast
    have x0: "x |\<notin>| edom E0" using t by (rule key)
    have xm0: "x |\<notin>| fmdom (m ++\<^sub>f fmmap smono (ebinds E0))" using xm x0 by simp
    have "E \<in> epinsts_free (fmupd x \<sigma> (m ++\<^sub>f fmmap smono (ebinds E0))) (erow E0)"
      using epinsts_free_upd_iff[OF xm0] E xE' A E0 by blast
    then have "E \<in> epinsts_free (fmupd x \<sigma> m ++\<^sub>f fmmap smono (ebinds E0)) (erow E0)"
      by (simp only: upd[OF x0])
    then have "E \<in> epinsts (EP (fmupd x \<sigma> m) T)" using t f by (rule epinsts_I)
    then show "E \<in> epinsts (\<lblot>x : \<sigma>\<rblot> \<Gamma>)" using \<Gamma> by simp
  qed
qed

text \<open>A type substitution that does not touch the free variables of an environment polytype
  maps its instances to instances.\<close>

lemma epinsts_esubst_idle:
  assumes \<theta>: "valid_subst \<theta>" and idle: "sdom \<theta> \<inter> Ftv_ep \<Gamma> = {}" and E: "E \<in> epinsts \<Gamma>"
  shows "esubst \<theta> E \<in> epinsts \<Gamma>"
proof -
  obtain m T where \<Gamma>: "\<Gamma> = EP m T" by (cases \<Gamma>)
  have "E \<in> epinsts (EP m T)" using E \<Gamma> by simp
  then obtain E' where E': "E \<in> epinsts_free (m ++\<^sub>f fmmap smono (ebinds E')) (erow E')"
    and t: "tail_inst_ok (eptpvar T) E'" and f: "\<And>\<rho>. T = PFree \<rho> \<Longrightarrow> E' = Env fmempty \<rho>"
    by (rule epinsts_E) blast
  let ?E'' = "esubst \<theta> E'"
  have row: "erow E = erow E'" and dom: "edom E = fmdom m |\<union>| edom E'"
    using E' by (auto simp: epinsts_free_def)
  have bs: "\<And>y \<sigma>. fmlookup (m ++\<^sub>f fmmap smono (ebinds E')) y = Some \<sigma> \<Longrightarrow>
      \<exists>A. elookup E y = Some A \<and> A \<in> sinsts \<sigma>"
    using E' by (auto simp: epinsts_free_def)
  have t'': "tail_inst_ok (eptpvar T) ?E''"
  proof -
    have vE': "valid_env E'" and d: "edom E' |\<inter>| eptpvar T = {||}" and p: "eptpvar T |\<subseteq>| pvar (erow E')"
      using t by (simp_all add: tail_inst_ok_def)
    have d': "edom (snd \<theta> (erow E')) |\<inter>| pvar (erow E') = {||}"
      and p': "pvar (erow E') |\<subseteq>| pvar (erow (snd \<theta> (erow E')))"
      using \<theta> by (simp_all add: valid_substD)
    show ?thesis
      unfolding tail_inst_ok_def using valid_esubst[OF \<theta> vE'] d d' p p'
      by (auto simp: edom_esubst)
  qed
  have f'': "?E'' = Env fmempty \<rho>" if "T = PFree \<rho>" for \<rho>
  proof -
    have "Inr \<rho> \<notin> sdom \<theta>" using idle \<Gamma> that by auto
    then show ?thesis using f[OF that] by (simp add: in_sdom_iff)
  qed
  have "esubst \<theta> E \<in> epinsts_free (m ++\<^sub>f fmmap smono (ebinds ?E'')) (erow ?E'')"
    unfolding epinsts_free_def
  proof (intro CollectI conjI allI impI)
    show "erow (esubst \<theta> E) = erow ?E''" using row by simp
    show "edom (esubst \<theta> E) = fmdom (m ++\<^sub>f fmmap smono (ebinds ?E''))"
      using row dom by (auto simp: edom_esubst)
    fix y \<sigma>
    assume y: "fmlookup (m ++\<^sub>f fmmap smono (ebinds ?E'')) y = Some \<sigma>"
    show "\<exists>A. elookup (esubst \<theta> E) y = Some A \<and> A \<in> sinsts \<sigma>"
    proof (cases "y |\<in>| edom ?E''")
      case True
      with y obtain C where C: "elookup ?E'' y = Some C" and \<sigma>: "\<sigma> = smono C" by auto
      have "elookup (esubst \<theta> E) y = elookup ?E'' y"
      proof (cases "y |\<in>| edom (snd \<theta> (erow E'))")
        case True
        then show ?thesis using row by (simp add: elookup_esubst)
      next
        case False
        with \<open>y |\<in>| edom ?E''\<close> have yE': "y |\<in>| edom E'" by (simp add: edom_esubst)
        then obtain C' where C': "elookup E' y = Some C'"
          by (cases "elookup E' y") (simp_all add: elookup_None_iff)
        then have "fmlookup (m ++\<^sub>f fmmap smono (ebinds E')) y = Some (smono C')" using yE' by simp
        then have "elookup E y = Some C'" using bs by fastforce
        then show ?thesis using False C' row by (simp add: elookup_esubst)
      qed
      then show ?thesis using C \<sigma> by simp
    next
      case False
      with y have my: "fmlookup m y = Some \<sigma>" by simp
      have nE': "y |\<notin>| edom E'" and nr: "y |\<notin>| edom (snd \<theta> (erow E'))"
        using False by (simp_all add: edom_esubst)
      have "fmlookup (m ++\<^sub>f fmmap smono (ebinds E')) y = Some \<sigma>" using my nE' by simp
      then obtain A where A: "elookup E y = Some A" "A \<in> sinsts \<sigma>" using bs by blast
      then obtain \<psi> where \<psi>: "valid_inst \<psi>" and A\<psi>: "A = sinst \<psi> \<sigma>"
        unfolding sinsts_def by blast
      have "Ftv \<sigma> \<subseteq> Ftv_ep \<Gamma>" using my \<Gamma> Ftv_ep_lookup[of \<Gamma> y \<sigma>] by simp
      then have "sdom \<theta> \<inter> Ftv \<sigma> = {}" using idle by blast
      then have s\<sigma>: "ssubst \<theta> \<sigma> = \<sigma>" by (rule ssubst_idle)
      have "tsubst \<theta> A = sinst (\<psi> \<circ>\<^sub>s \<theta>) \<sigma>"
        using A\<psi> sinst_ssubst[of \<psi> \<theta> \<sigma>] s\<sigma> by simp
      moreover have "sinst (\<psi> \<circ>\<^sub>s \<theta>) \<sigma> \<in> sinsts \<sigma>"
        using valid_inst_scomp[OF \<psi> \<theta>] by (rule sinst_in_sinsts)
      moreover have "elookup (esubst \<theta> E) y = Some (tsubst \<theta> A)"
        using A(1) nr row by (simp add: elookup_esubst)
      ultimately show ?thesis by auto
    qed
  qed
  then have "esubst \<theta> E \<in> epinsts (EP m T)" using t'' f'' by (rule epinsts_I)
  then show ?thesis using \<Gamma> by simp
qed

subsubsection \<open>A closure more general than collect\<close>

text \<open>The free type variables of the instance of a valid scheme by an instantiation contain the
  images of its bound variables: no binding added by the instance of a bound tail hides a
  binding of the scheme.\<close>

lemma ftv_env_add_ebinds: "ftv_env F \<subseteq> ftv_env (Env (M ++\<^sub>f ebinds F) (erow F))"
proof
  fix u
  assume "u \<in> ftv_env F"
  then consider "u = Inr (erow F)" | y A where "elookup F y = Some A" "u \<in> ftv A"
    by (cases F) (auto simp: ftv_env_iff)
  then show "u \<in> ftv_env (Env (M ++\<^sub>f ebinds F) (erow F))"
  proof cases
    case 1
    then show ?thesis by (simp add: ftv_env_iff)
  next
    case (2 y A)
    have "y |\<in>| edom F" using 2(1) elookup_None_iff[of F y] by auto
    then have "fmlookup (M ++\<^sub>f ebinds F) y = Some A" using 2(1) by simp
    then show ?thesis unfolding ftv_env_iff using 2(2) by blast
  qed
qed

lemma ftv_vimg_sinst:
  "valid_sty \<sigma> \<Longrightarrow> valid_inst \<phi> \<Longrightarrow> v \<in> Btv \<sigma> \<Longrightarrow> ftv (vimg \<phi> v) \<subseteq> ftv (sinst \<phi> \<sigma>)"
  and ftv_vimg_sinst_env:
  "valid_senv e \<Longrightarrow> valid_inst \<phi> \<Longrightarrow> v \<in> Btv_env e \<Longrightarrow> ftv (vimg \<phi> v) \<subseteq> ftv_env (sinst_env \<phi> e)"
proof (induction \<sigma> and e)
  case (SFun s t)
  then show ?case by auto
next
  case (SE m t)
  from SE.prems(3) consider "v \<in> stail_btv t" | x s where "fmlookup m x = Some s" "v \<in> Btv s"
    by (auto simp: Btv_env_iff)
  then show ?case
  proof cases
    case 1
    then obtain \<rho> where t: "t = TBnd \<rho>" and v: "v = Inr \<rho>" by (cases t) auto
    have "ftv_env (snd \<phi> \<rho>) \<subseteq> ftv_env (Env (fmmap (sinst \<phi>) m ++\<^sub>f ebinds (snd \<phi> \<rho>)) (erow (snd \<phi> \<rho>)))"
      by (rule ftv_env_add_ebinds)
    then show ?thesis using t v by simp
  next
    case (2 x s)
    have s: "s \<in> fmran' m" using 2(1) by (rule fmran'I)
    have "valid_sty s" using SE.prems(1) 2(1) by auto
    then have "ftv (vimg \<phi> v) \<subseteq> ftv (sinst \<phi> s)" using SE.IH[OF s] SE.prems(2) 2(2) by blast
    moreover have "elookup (sinst_env \<phi> (SE m t)) x = Some (sinst \<phi> s)"
      using elookup_sinst_env[OF SE.prems(1,2)] 2(1) by simp
    ultimately show ?thesis using ftv_elookup_subset by blast
  qed
qed auto

lemma fresh_env_inst_epinsts: "fresh_env_inst Y \<Gamma> \<in> epinsts \<Gamma>"
proof -
  obtain m T where \<Gamma>: "\<Gamma> = EP m T" by (cases \<Gamma>)
  have free: "Env (fmmap_keys (\<lambda>x \<sigma>. sinst (fresh_inst Y (Suc x)) \<sigma>) m) \<rho> \<in> epinsts_free m \<rho>" for \<rho>
    by (auto simp: epinsts_free_def intro: sinst_in_sinsts)
  show ?thesis
  proof (cases T)
    case (PFree \<rho>)
    then show ?thesis using \<Gamma> free by (simp add: fresh_env_inst_def)
  next
    case (PAll X)
    let ?\<rho> = "fresh_ev {\<rho>. Inr \<rho> \<in> Y} 0 (EVar X 0)"
    have "tail_inst_ok X (Env fmempty ?\<rho>)" by (simp add: tail_inst_ok_def)
    moreover have "fresh_env_inst Y \<Gamma> \<in>
        epinsts_free (m ++\<^sub>f fmmap smono (ebinds (Env fmempty ?\<rho>))) (erow (Env fmempty ?\<rho>))"
      using \<Gamma> PAll free[of ?\<rho>] by (simp add: fresh_env_inst_def)
    ultimately show ?thesis using \<Gamma> PAll by (auto intro: epinsts_PAll_I)
  qed
qed

text \<open>For the case of composition (note H13): the instance of \<open>\<Gamma>\<close> by fresh variables (different
  for different bindings, and a fresh tail for a quantified tail) has a closure that is more
  general than \<open>collect(\<Gamma>)\<close>, since each fresh variable is in one place and not in \<open>F\<close>.\<close>

lemma closure_fresh_inst:
  assumes finX: "finite X" and FX: "F \<subseteq> X" and GX: "Ftv_ep \<Gamma> \<subseteq> X" and v\<Gamma>: "valid_ep \<Gamma>"
  shows "closure (fresh_env_inst X \<Gamma>) F \<preceq>\<^sub>e qcollect \<Gamma>"
  unfolding gen_inst_env_iff sinsts_env_collect
proof
  obtain m T where \<Gamma>: "\<Gamma> = EP m T" by (cases \<Gamma>)
  let ?E = "fresh_env_inst X \<Gamma>"
  let ?Q = "clos_vars ?E F"
  define Xl where "Xl = {\<alpha>. Inl \<alpha> \<in> X}"
  define Xr where "Xr = {\<rho>. Inr \<rho> \<in> X}"
  define a where "a = (\<lambda>(x, i). fresh_tvar Xl (prod_encode (Suc x, i)))"
  define b where "b = (\<lambda>(x, \<rho>). fresh_ev Xr (Suc x) \<rho>)"
  have finXl: "finite Xl" and finXr: "finite Xr" using finX by (simp_all add: Xl_def Xr_def)
  have aX: "Inl (a p) \<notin> X" for p
    using fresh_tvar_notin[OF finXl] by (cases p) (auto simp: a_def Xl_def)
  have bX: "Inr (b p) \<notin> X" for p
    using fresh_ev_notin[OF finXr] by (cases p) (auto simp: b_def Xr_def)
  have inja: "inj a"
    by (rule injI) (auto simp: a_def inj_eq[OF inj_fresh_tvar] split: prod.splits)
  have injb: "inj b"
    by (rule injI) (auto simp: b_def split: prod.splits)
  have pb: "pvar (b p) = pvar (snd p)" for p by (cases p) (simp add: b_def)
  have fi: "fresh_inst X (Suc x) = (\<lambda>i. TVar (a (x, i)), \<lambda>\<rho>. Env fmempty (b (x, \<rho>)))" for x
    by (simp add: fresh_inst_def a_def b_def Xl_def Xr_def)
  define \<rho>t where "\<rho>t = (case T of PFree \<rho> \<Rightarrow> \<rho> | PAll Z \<Rightarrow> fresh_ev Xr 0 (EVar Z 0))"
  have Erow: "erow ?E = \<rho>t" using \<Gamma> by (cases T) (simp_all add: fresh_env_inst_def \<rho>t_def Xr_def)
  have Elk: "elookup ?E y = map_option (sinst (fresh_inst X (Suc y))) (fmlookup m y)" for y
    using \<Gamma> by (simp add: fresh_env_inst_def)
  have \<rho>tb: "\<rho>t \<noteq> b p" for p
  proof (cases T)
    case (PFree \<rho>)
    have "Inr \<rho> \<in> X" using GX \<Gamma> PFree by simp
    then show ?thesis using bX[of p] PFree by (auto simp: \<rho>t_def)
  next
    case (PAll Z)
    then show ?thesis by (cases p) (simp add: \<rho>t_def b_def)
  qed
  have m_valid: "valid_sty \<sigma>" if "fmlookup m y = Some \<sigma>" for y \<sigma>
    using v\<Gamma> \<Gamma> that by auto
  have m_Ftv: "Ftv \<sigma> \<subseteq> X" if "fmlookup m y = Some \<sigma>" for y \<sigma>
    using that \<Gamma> Ftv_ep_lookup[of \<Gamma> y \<sigma>] GX by auto
  have ftvE: "u \<in> Ftv \<sigma> \<or> (\<exists>i. Inl i \<in> Btv \<sigma> \<and> u = Inl (a (y, i))) \<or> (\<exists>\<rho>. Inr \<rho> \<in> Btv \<sigma> \<and> u = Inr (b (y, \<rho>)))"
    if "u \<in> ftv (sinst (fresh_inst X (Suc y)) \<sigma>)" for u y \<sigma>
    using that[unfolded fi] by (rule ftv_sinst_fresh)
  have occ: "ftv (vimg (fresh_inst X (Suc y)) w) \<subseteq> ftv (sinst (fresh_inst X (Suc y)) \<sigma>)"
    if "fmlookup m y = Some \<sigma>" "w \<in> Btv \<sigma>" for y \<sigma> w
    using m_valid[OF that(1)] valid_inst_fresh_inst that(2) by (rule ftv_vimg_sinst)
  have in_one: "u \<in> ?Q" if y: "fmlookup m y = Some \<sigma>" and u: "u \<in> ftv (sinst (fresh_inst X (Suc y)) \<sigma>)"
    and uX: "u \<notin> X" and ut: "u \<noteq> Inr \<rho>t"
    and own: "\<And>z \<tau>. fmlookup m z = Some \<tau> \<Longrightarrow> u \<in> ftv (sinst (fresh_inst X (Suc z)) \<tau>) \<Longrightarrow> z = y"
    for u y \<sigma>
  proof -
    have "u \<noteq> Inr (erow ?E)" using ut Erow by simp
    moreover have "\<exists>!z. \<exists>C. elookup ?E z = Some C \<and> u \<in> ftv C"
    proof (rule ex1I)
      show "\<exists>C. elookup ?E y = Some C \<and> u \<in> ftv C" using y u by (simp add: Elk)
      fix z
      assume "\<exists>C. elookup ?E z = Some C \<and> u \<in> ftv C"
      then obtain \<tau> where "fmlookup m z = Some \<tau>" "u \<in> ftv (sinst (fresh_inst X (Suc z)) \<tau>)"
        by (auto simp: Elk)
      then show "z = y" by (rule own)
    qed
    ultimately have "one_place ?E u" by (simp add: one_place_def)
    moreover have "u \<notin> F" using uX FX by blast
    ultimately show ?thesis by (simp add: clos_vars_def)
  qed
  have inQa: "Inl (a (y, i)) \<in> ?Q" if y: "fmlookup m y = Some \<sigma>" and i: "Inl i \<in> Btv \<sigma>" for y \<sigma> i
  proof (rule in_one[OF y])
    show "Inl (a (y, i)) \<in> ftv (sinst (fresh_inst X (Suc y)) \<sigma>)"
      using occ[OF y i] by (simp add: fi)
    show "Inl (a (y, i)) \<notin> X" by (rule aX)
    show "Inl (a (y, i)) \<noteq> Inr \<rho>t" by simp
    fix z \<tau>
    assume z: "fmlookup m z = Some \<tau>" and in_z: "Inl (a (y, i)) \<in> ftv (sinst (fresh_inst X (Suc z)) \<tau>)"
    from ftvE[OF in_z] show "z = y"
    proof (elim disjE exE conjE)
      assume "Inl (a (y, i)) \<in> Ftv \<tau>"
      with m_Ftv[OF z] aX show ?thesis by blast
    next
      fix j assume "Inl (a (y, i)) = Inl (a (z, j))"
      then show ?thesis using inja by (auto dest: injD)
    qed simp
  qed
  have inQb: "Inr (b (y, \<rho>)) \<in> ?Q" if y: "fmlookup m y = Some \<sigma>" and r: "Inr \<rho> \<in> Btv \<sigma>" for y \<sigma> \<rho>
  proof (rule in_one[OF y])
    show "Inr (b (y, \<rho>)) \<in> ftv (sinst (fresh_inst X (Suc y)) \<sigma>)"
      using occ[OF y r] by (simp add: fi)
    show "Inr (b (y, \<rho>)) \<notin> X" by (rule bX)
    show "Inr (b (y, \<rho>)) \<noteq> Inr \<rho>t" using \<rho>tb[of "(y, \<rho>)"] by auto
    fix z \<tau>
    assume z: "fmlookup m z = Some \<tau>" and in_z: "Inr (b (y, \<rho>)) \<in> ftv (sinst (fresh_inst X (Suc z)) \<tau>)"
    from ftvE[OF in_z] show "z = y"
    proof (elim disjE exE conjE)
      assume "Inr (b (y, \<rho>)) \<in> Ftv \<tau>"
      with m_Ftv[OF z] bX show ?thesis by blast
    next
      fix j assume "Inr (b (y, \<rho>)) = Inl (a (z, j))"
      then show ?thesis by simp
    next
      fix \<rho>' assume "Inr (b (y, \<rho>)) = Inr (b (z, \<rho>'))"
      then show ?thesis using injb by (auto dest: injD)
    qed
  qed
  have inQt: "Inr \<rho>t \<in> ?Q" if T: "T = PAll Z" for Z
  proof -
    have tX: "Inr \<rho>t \<notin> X"
      using fresh_ev_notin[OF finXr] T by (auto simp: \<rho>t_def Xr_def)
    have "Inr \<rho>t \<notin> ftv C" if "elookup ?E z = Some C" for z C
    proof
      assume in_C: "Inr \<rho>t \<in> ftv C"
      from that obtain \<tau> where z: "fmlookup m z = Some \<tau>" and C: "C = sinst (fresh_inst X (Suc z)) \<tau>"
        by (auto simp: Elk)
      from ftvE[OF in_C[unfolded C]] show False
      proof (elim disjE exE conjE)
        assume "Inr \<rho>t \<in> Ftv \<tau>"
        with m_Ftv[OF z] tX show False by blast
      next
        fix i assume "Inr \<rho>t = Inl (a (z, i))"
        then show False by simp
      next
        fix \<rho>' assume "Inr \<rho>t = Inr (b (z, \<rho>'))"
        with \<rho>tb show False by simp
      qed
    qed
    then have "one_place ?E (Inr \<rho>t)" using Erow by (simp add: one_place_def)
    moreover have "Inr \<rho>t \<notin> F" using tX FX by blast
    ultimately show ?thesis by (simp add: clos_vars_def)
  qed
  fix E1
  assume "E1 \<in> epinsts \<Gamma>"
  then have "E1 \<in> epinsts (EP m T)" using \<Gamma> by simp
  then obtain E' where E1: "E1 \<in> epinsts_free (m ++\<^sub>f fmmap smono (ebinds E')) (erow E')"
    and t: "tail_inst_ok (eptpvar T) E'" and f: "\<And>\<rho>. T = PFree \<rho> \<Longrightarrow> E' = Env fmempty \<rho>"
    by (rule epinsts_E) blast
  obtain \<phi>s where \<phi>s: "\<And>x. valid_inst (\<phi>s x)"
    and lk: "\<And>x \<sigma>. fmlookup (m ++\<^sub>f fmmap smono (ebinds E')) x = Some \<sigma> \<Longrightarrow>
      elookup E1 x = Some (sinst (\<phi>s x) \<sigma>)"
    using E1 by (rule epinsts_free_choice) blast
  have dm: "fmdom m |\<subseteq>| eptpvar T" using v\<Gamma> \<Gamma> by simp
  have mE': "y |\<notin>| edom E'" if "fmlookup m y = Some \<sigma>" for y \<sigma>
  proof -
    have "y |\<in>| eptpvar T" using that dm by (auto dest: fmdomI)
    then show ?thesis using t by (auto simp: tail_inst_ok_def)
  qed
  define \<phi>' where "\<phi>' = (\<lambda>\<beta>. if \<beta> \<in> range a then (case inv a \<beta> of (x, i) \<Rightarrow> fst (\<phi>s x) i) else TVar \<beta>,
    \<lambda>r. if r \<in> range b then (case inv b r of (x, \<rho>) \<Rightarrow> snd (\<phi>s x) \<rho>) else if r = \<rho>t then E' else Env fmempty r)"
  have \<phi>'a: "fst \<phi>' (a (x, i)) = fst (\<phi>s x) i" for x i
    using inja by (simp add: \<phi>'_def)
  have \<phi>'b: "snd \<phi>' (b (x, \<rho>)) = snd (\<phi>s x) \<rho>" for x \<rho>
    using injb by (simp add: \<phi>'_def)
  have \<phi>'t: "snd \<phi>' \<rho>t = E'"
    using \<rho>tb by (auto simp: \<phi>'_def)
  have E'_t: "tail_inst_ok (pvar \<rho>t) E'"
    using t by (cases T) (simp_all add: \<rho>t_def)
  have v\<phi>': "valid_inst \<phi>'"
  proof -
    have "valid_ty (fst \<phi>' \<beta>)" for \<beta> using \<phi>s by (simp add: \<phi>'_def valid_instD split: prod.split)
    moreover have "valid_env (snd \<phi>' r) \<and> edom (snd \<phi>' r) |\<inter>| pvar r = {||} \<and>
        pvar r |\<subseteq>| pvar (erow (snd \<phi>' r))" for r
    proof (cases "r \<in> range b")
      case True
      then obtain x \<rho> where r: "r = b (x, \<rho>)" by auto
      show ?thesis unfolding r \<phi>'b using \<phi>s[of x] pb[of "(x, \<rho>)"] by (simp add: valid_instD)
    next
      case False
      show ?thesis
      proof (cases "r = \<rho>t")
        case True
        then show ?thesis using E'_t \<phi>'t by (simp add: tail_inst_ok_def)
      next
        case r: False
        then show ?thesis using False by (simp add: \<phi>'_def)
      qed
    qed
    ultimately show ?thesis by (simp add: valid_inst_def)
  qed
  let ?\<psi> = "srestrict \<phi>' ?Q"
  have \<phi>'X: "vimg \<phi>' u = var_ty u" if "u \<in> X" for u
  proof (cases u)
    case (Inl \<beta>)
    have "\<beta> \<notin> range a" using that Inl aX by auto
    then show ?thesis using Inl by (simp add: \<phi>'_def)
  next
    case (Inr r)
    have nb: "r \<notin> range b" using that Inr bX by auto
    have "snd \<phi>' r = Env fmempty r"
    proof (cases "r = \<rho>t")
      case True
      show ?thesis
      proof (cases T)
        case (PFree \<rho>)
        then show ?thesis using True f \<phi>'t by (simp add: \<rho>t_def)
      next
        case (PAll Z)
        have "Inr \<rho>t \<notin> X" using fresh_ev_notin[OF finXr] PAll by (auto simp: \<rho>t_def Xr_def)
        then show ?thesis using True \<open>u \<in> X\<close> Inr by simp
      qed
    next
      case False
      then show ?thesis using nb by (simp add: \<phi>'_def)
    qed
    then show ?thesis using Inr by simp
  qed
  have \<psi>X: "vimg ?\<psi> u = var_ty u" if "u \<in> X" for u
    using \<phi>'X[OF that] by (simp add: vimg_srestrict)
  have \<psi>t: "snd ?\<psi> \<rho>t = E'"
  proof (cases T)
    case (PFree \<rho>)
    have "snd \<phi>' \<rho>t = Env fmempty \<rho>t" using PFree f \<phi>'t by (simp add: \<rho>t_def)
    then show ?thesis using PFree f by (simp add: srestrict_def \<rho>t_def)
  next
    case (PAll Z)
    then have "Inr \<rho>t \<in> ?Q" by (rule inQt)
    then show ?thesis using \<phi>'t by (simp add: srestrict_def)
  qed
  have bind: "tsubst ?\<psi> (sinst (fresh_inst X (Suc y)) \<sigma>) = sinst (\<phi>s y) \<sigma>"
    if y: "fmlookup m y = Some \<sigma>" for y \<sigma>
  proof -
    have "tsubst ?\<psi> (sinst (fresh_inst X (Suc y)) \<sigma>) =
        sinst (fresh_inst X (Suc y) \<circ>\<^sub>s ?\<psi>) (ssubst ?\<psi> \<sigma>)"
      by (rule sinst_ssubst[symmetric])
    also have "ssubst ?\<psi> \<sigma> = \<sigma>"
    proof (rule ssubst_idle)
      show "sdom ?\<psi> \<inter> Ftv \<sigma> = {}" using m_Ftv[OF y] \<psi>X by (auto simp: in_sdom_vimg)
    qed
    also have "sinst (fresh_inst X (Suc y) \<circ>\<^sub>s ?\<psi>) \<sigma> = sinst (\<phi>s y) \<sigma>"
    proof (rule sinst_cong)
      fix w
      assume w: "w \<in> Btv \<sigma>"
      show "vimg (fresh_inst X (Suc y) \<circ>\<^sub>s ?\<psi>) w = vimg (\<phi>s y) w"
      proof (cases w)
        case (Inl i)
        have "Inl (a (y, i)) \<in> ?Q" using inQa[OF y] w Inl by simp
        then show ?thesis using Inl by (simp add: fi srestrict_def \<phi>'a)
      next
        case (Inr \<rho>)
        have "Inr (b (y, \<rho>)) \<in> ?Q" using inQb[OF y] w Inr by simp
        then show ?thesis using Inr by (simp add: fi srestrict_def \<phi>'b)
      qed
    qed
    finally show ?thesis .
  qed
  have "E1 = esubst ?\<psi> ?E"
  proof (rule env_eqI)
    show "erow E1 = erow (esubst ?\<psi> ?E)"
      using E1 Erow \<psi>t by (simp add: epinsts_free_def)
    fix z
    show "elookup E1 z = elookup (esubst ?\<psi> ?E) z"
    proof (cases "z |\<in>| edom E'")
      case True
      then obtain C where C: "elookup E' z = Some C"
        by (cases "elookup E' z") (simp_all add: elookup_None_iff)
      then have "fmlookup (m ++\<^sub>f fmmap smono (ebinds E')) z = Some (smono C)" using True by simp
      then have "elookup E1 z = Some C" using lk by fastforce
      then show ?thesis using True C Erow \<psi>t by (simp add: elookup_esubst)
    next
      case False
      show ?thesis
      proof (cases "fmlookup m z")
        case None
        then have "z |\<notin>| edom E1" using E1 False by (auto simp: epinsts_free_def fmdom_notI)
        then show ?thesis using None False Erow \<psi>t by (simp add: elookup_esubst Elk elookup_None_iff)
      next
        case (Some \<sigma>)
        then have "elookup E1 z = Some (sinst (\<phi>s z) \<sigma>)" using lk[of z \<sigma>] False by simp
        then show ?thesis using Some False Erow \<psi>t bind[OF Some] by (simp add: elookup_esubst Elk)
      qed
    qed
  qed
  then have "E1 = sinst_env \<phi>' (closure ?E F)" by (simp only: sinst_env_closure)
  with v\<phi>' show "E1 \<in> sinsts_env (closure ?E F)" unfolding sinsts_env_def by blast
qed

subsubsection \<open>Generalization and instantiation\<close>

text \<open>An instance of a scheme with one more closed variable \<open>v\<close> is a substitution instance of an
  instance of the scheme, by a substitution that is the identity on a given finite set without
  \<open>v\<close> (for rules TypeGen and EnvGen; notes G25 and H13).\<close>

lemma sclose1_subst:
  assumes ok: "gen_name_ok v w" and \<phi>: "valid_inst \<phi>"
  shows "vimg (map_subst (sclose1_tmap v w) (sclose1_emap v w) \<phi>) u = (if u = v then vimg \<phi> w else var_ty u)"
    and "valid_subst (map_subst (sclose1_tmap v w) (sclose1_emap v w) \<phi>)"
proof -
  let ?\<theta> = "map_subst (sclose1_tmap v w) (sclose1_emap v w) \<phi>"
  show vi: "vimg ?\<theta> u = (if u = v then vimg \<phi> w else var_ty u)" for u
    using ok by (cases v; cases w; cases u) auto
  have "sdom ?\<theta> \<subseteq> {v}" using vi by (auto simp: in_sdom_vimg split: if_splits)
  then have fin: "finite (sdom ?\<theta>)" by (rule finite_subset) simp
  have "valid_ty (fst ?\<theta> \<alpha>)" for \<alpha> using \<phi> by (simp add: valid_instD split: option.split)
  moreover have "valid_env (snd ?\<theta> \<rho>) \<and> edom (snd ?\<theta> \<rho>) |\<inter>| pvar \<rho> = {||} \<and>
      pvar \<rho> |\<subseteq>| pvar (erow (snd ?\<theta> \<rho>))" for \<rho>
  proof (cases "v = Inr \<rho>")
    case True
    with ok obtain \<rho>' where w: "w = Inr \<rho>'" and p: "pvar \<rho>' = pvar \<rho>" by (cases w) auto
    have "snd ?\<theta> \<rho> = snd \<phi> \<rho>'" using True w by simp
    then show ?thesis using \<phi> p[symmetric] by (simp add: valid_instD)
  next
    case False
    have "snd ?\<theta> \<rho> = Env fmempty \<rho>" using vi[of "Inr \<rho>"] False by simp
    then show ?thesis by simp
  qed
  ultimately show "valid_subst ?\<theta>" using fin by (simp add: valid_subst_def)
qed

lemma sinsts_sclose1_decomp:
  assumes A: "A \<in> sinsts (sclose1 v w \<sigma>)" and ok: "gen_name_ok v w" and fin: "finite X" and vX: "v \<notin> X"
  obtains \<theta> B where "valid_subst \<theta>" and "B \<in> sinsts \<sigma>" and "A = tsubst \<theta> B"
    and "\<And>u. u \<in> X \<Longrightarrow> vimg \<theta> u = var_ty u"
proof -
  from A obtain \<phi> where \<phi>: "valid_inst \<phi>" and A_eq: "A = sinst \<phi> (sclose1 v w \<sigma>)"
    unfolding sinsts_def by blast
  let ?\<theta>1 = "map_subst (sclose1_tmap v w) (sclose1_emap v w) \<phi>"
  have v1: "valid_subst ?\<theta>1" using ok \<phi> by (rule sclose1_subst(2))
  have "A = sinst \<phi> (ssubst ?\<theta>1 \<sigma>)"
    using A_eq by (simp add: sclose1_def sinst_sclose_map_ssubst)
  then have "A \<in> sinsts (ssubst ?\<theta>1 \<sigma>)" using \<phi> by (simp add: sinst_in_sinsts)
  then obtain \<theta> B where \<theta>: "valid_subst \<theta>" and B: "B \<in> sinsts \<sigma>" and AB: "A = tsubst \<theta> B"
    and agree: "\<And>u. u \<in> X \<Longrightarrow> vimg \<theta> u = vimg ?\<theta>1 u"
    using sinsts_ssubst_fresh[OF v1 _ fin] by blast
  have idX: "vimg \<theta> u = var_ty u" if "u \<in> X" for u
    using agree[OF that] sclose1_subst(1)[OF ok \<phi>, of u] that vX by auto
  show ?thesis by (rule that[OF \<theta> B AB]) (simp add: idX)
qed

text \<open>Renaming a variable to one of the same kind (with the same prohibited variables).\<close>

definition vren :: "tvar + evar \<Rightarrow> tvar + evar \<Rightarrow> subst" where
  "vren v w = (\<lambda>\<alpha>. if v = Inl \<alpha> then var_ty w else TVar \<alpha>,
     \<lambda>\<rho>. if v = Inr \<rho> then (case w of Inr \<rho>' \<Rightarrow> Env fmempty \<rho>' | Inl _ \<Rightarrow> Env fmempty \<rho>) else Env fmempty \<rho>)"

lemma vimg_vren: "gen_name_ok v w \<Longrightarrow> vimg (vren v w) u = (if u = v then var_ty w else var_ty u)"
  by (cases v; cases w; cases u) (auto simp: vren_def)

lemma valid_vren: "gen_name_ok v w \<Longrightarrow> valid_subst (vren v w)"
proof -
  assume ok: "gen_name_ok v w"
  have "sdom (vren v w) \<subseteq> {v}" using vimg_vren[OF ok] by (auto simp: in_sdom_vimg split: if_splits)
  then have fin: "finite (sdom (vren v w))" by (rule finite_subset) simp
  have "valid_ty (fst (vren v w) \<alpha>)" for \<alpha> using ok by (cases v; cases w) (auto simp: vren_def)
  moreover have "valid_env (snd (vren v w) \<rho>) \<and> edom (snd (vren v w) \<rho>) |\<inter>| pvar \<rho> = {||} \<and>
      pvar \<rho> |\<subseteq>| pvar (erow (snd (vren v w) \<rho>))" for \<rho>
    using ok by (cases v; cases w) (auto simp: vren_def)
  ultimately show ?thesis using fin by (simp add: valid_subst_def)
qed

lemma gen_name_ok_sym: "gen_name_ok v w \<Longrightarrow> gen_name_ok w v"
  by (cases v; cases w) auto

lemma fresh_name:
  assumes "finite V"
  obtains w where "w \<notin> V" and "gen_name_ok v w"
proof (cases v)
  case (Inl \<alpha>)
  have "fresh_tvar {\<alpha>. Inl \<alpha> \<in> V} 0 \<notin> {\<alpha>. Inl \<alpha> \<in> V}" using assms by (intro fresh_tvar_notin) simp
  then show ?thesis using Inl by (intro that[of "Inl (fresh_tvar {\<alpha>. Inl \<alpha> \<in> V} 0)"]) simp_all
next
  case (Inr \<rho>)
  have "fresh_ev {\<rho>. Inr \<rho> \<in> V} 0 \<rho> \<notin> {\<rho>. Inr \<rho> \<in> V}" using assms by (intro fresh_ev_notin) simp
  then show ?thesis using Inr by (intro that[of "Inr (fresh_ev {\<rho>. Inr \<rho> \<in> V} 0 \<rho>)"]) simp_all
qed

lemma sinsts_spinst_subset: "valid_inst \<phi> \<Longrightarrow> sinsts (spinst \<phi> S \<sigma>) \<subseteq> sinsts \<sigma>"
proof
  fix A
  assume \<phi>: "valid_inst \<phi>" and "A \<in> sinsts (spinst \<phi> S \<sigma>)"
  then obtain \<psi> where \<psi>: "valid_inst \<psi>" and A: "A = sinst \<psi> (spinst \<phi> S \<sigma>)"
    unfolding sinsts_def by blast
  have "A = sinst (sover \<phi> S \<psi>) \<sigma>" using A by (simp add: sinst_spinst)
  moreover have "valid_inst (sover \<phi> S \<psi>)" using \<phi> \<psi> by (rule valid_sover)
  ultimately show "A \<in> sinsts \<sigma>" by (simp add: sinst_in_sinsts)
qed


lemma edom_snd_vren [simp]: "edom (snd (vren v w) \<rho>) = {||}"
  by (simp add: vren_def split: sum.split)

text \<open>The tail of an instance has at least the prohibited variables of the tail.\<close>

lemma epinsts_pvar_row: "E \<in> epinsts \<Gamma> \<Longrightarrow> eptpvar (eptl \<Gamma>) |\<subseteq>| pvar (erow E)"
proof -
  assume E: "E \<in> epinsts \<Gamma>"
  obtain m T where \<Gamma>: "\<Gamma> = EP m T" by (cases \<Gamma>)
  have "E \<in> epinsts (EP m T)" using E \<Gamma> by simp
  then obtain E' where E': "E \<in> epinsts_free (m ++\<^sub>f fmmap smono (ebinds E')) (erow E')"
    and t: "tail_inst_ok (eptpvar T) E'"
    by (rule epinsts_E) blast
  have "erow E = erow E'" using E' by (simp add: epinsts_free_def)
  then show ?thesis using t \<Gamma> by (simp add: tail_inst_ok_def)
qed

subsubsection \<open>The proof of Lemma 6\<close>

text \<open>Lemma 6 is proved for every instance \<open>T\<close> of \<open>\<E>\<close> by induction on the derivation, as in
  the revised proof (notes G25 and H13).  In case Comp the instance of \<open>\<Gamma>'\<close> by fresh variables
  (\<open>closure_fresh_inst\<close>) and Lemma 3 are used.  In cases TypeGen and EnvGen, an instance is a
  substitution instance of an instance of the premise, by a substitution that is the identity
  on the free variables of the context (\<open>sinsts_sclose1_decomp\<close>, Lemma 8); in case EnvGen the
  generalized variable is first renamed to a fresh one in the other bindings.  In case TailGen,
  the instance of the quantified tail is substituted for the free tail by Lemma 8.  In cases
  VarT and LamT the instance of the quantified tail binds the variable, and the second form of
  rule Lam is used.\<close>

theorem Lemma_6_inst: "\<Gamma> \<turnstile> M : \<E> \<Longrightarrow> T \<in> uinsts \<E> \<Longrightarrow> qcollect \<Gamma> \<triangleright> M : T"
proof (induction arbitrary: T rule: mltyping.induct)
  case (Var x \<Gamma> \<sigma>)
  have T: "T \<in> sinsts \<sigma>" using Var.prems by simp
  have px: "x |\<in>| eptpvar (eptl \<Gamma>)" using Var.hyps by (simp add: valid_ep_ext)
  obtain E0 where E0: "E0 \<in> epinsts \<Gamma>" using epinsts_nonempty by blast
  have xE0: "x |\<notin>| edom E0" using E0 Var.hyps(1) px by (rule epinsts_edom_notin)
  have "\<lbrace>x : T\<rbrace> E0 \<in> epinsts (\<lblot>x : \<sigma>\<rblot> \<Gamma>)"
    unfolding epinsts_ext[OF Var.hyps(1) px] using T E0 xE0 by blast
  then have "\<lbrace>x : T\<rbrace> E0 \<in> sinsts_env (qcollect (\<lblot>x : \<sigma>\<rblot> \<Gamma>))" by (simp only: sinsts_env_collect)
  then obtain \<phi> where \<phi>: "valid_inst \<phi>" and E: "\<lbrace>x : T\<rbrace> E0 = sinst_env \<phi> (qcollect (\<lblot>x : \<sigma>\<rblot> \<Gamma>))"
    unfolding sinsts_env_def by blast
  have lk: "elookup (sinst_env \<phi> (qcollect (\<lblot>x : \<sigma>\<rblot> \<Gamma>))) x = Some T"
    unfolding E[symmetric] by simp
  have v: "valid_senv (qcollect (\<lblot>x : \<sigma>\<rblot> \<Gamma>))" using Var.hyps(2) by simp
  have to: "tail_only (qcollect (\<lblot>x : \<sigma>\<rblot> \<Gamma>))" by simp
  show ?case using v to \<phi> lk by (rule sdtyping.Var)
next
  case (Lam x A \<Gamma> M B \<sigma>)
  obtain m T0 where \<Gamma>: "\<Gamma> = EP m T0" by (cases \<Gamma>)
  let ?f = "\<lambda>x \<sigma>. srename (\<lambda>i. prod_encode (x, i)) (collect_ren x) \<sigma>"
  have "qcollect (\<lblot>x : smono A\<rblot> \<Gamma>) \<triangleright> M : B" by (rule Lam.IH) simp
  then have P: "SE (fmupd x (smono A) (fmmap_keys ?f m)) (collect_tail T0) \<triangleright> M : B"
    by (simp add: \<Gamma> fmmap_keys_fmupd')
  have c: "valid_sty (?f x \<sigma>)" using Lam.hyps(3) by (simp add: valid_srename)
  have to: "tail_only (SE (fmupd x (?f x \<sigma>) (fmmap_keys ?f m)) (collect_tail T0))"
    using tail_only_collect[of "\<lblot>x : \<sigma>\<rblot> \<Gamma>"] by (simp add: \<Gamma> fmmap_keys_fmupd')
  from P c to have "SE (fmupd x (?f x \<sigma>) (fmmap_keys ?f m)) (collect_tail T0) \<triangleright> Lam x M : A \<rightarrow> B"
    by (rule sdtyping.Lam)
  moreover have "T = A \<rightarrow> B" using Lam.prems by (simp only: uinsts_ug sinsts_smono singleton_iff)
  ultimately show ?case by (simp add: \<Gamma> fmmap_keys_fmupd')
next
  case (App \<Gamma> M A B N)
  have "qcollect \<Gamma> \<triangleright> M : A \<rightarrow> B" by (rule App.IH(1)) (simp only: uinsts_ug sinsts_smono singleton_iff)
  moreover have "qcollect \<Gamma> \<triangleright> N : A" by (rule App.IH(2)) simp
  ultimately have "qcollect \<Gamma> \<triangleright> App M N : B" by (rule sdtyping.App)
  moreover have "T = B" using App.prems by simp
  ultimately show ?case by simp
next
  case (Id \<Gamma>)
  from Id.prems obtain E where T: "T = TEnv E" and E: "E \<in> epinsts \<Gamma>" by auto
  from E have "E \<in> sinsts_env (qcollect \<Gamma>)" by (simp only: sinsts_env_collect)
  then obtain \<phi> where \<phi>: "valid_inst \<phi>" and E\<phi>: "E = sinst_env \<phi> (qcollect \<Gamma>)"
    unfolding sinsts_env_def by blast
  have "qcollect \<Gamma> \<triangleright> Id : TEnv (sinst_env \<phi> (qcollect \<Gamma>))"
    by (rule sdtyping.Id) (simp_all add: Id.hyps \<phi>)
  then show ?case by (simp only: T E\<phi>)
next
  case (Extn \<Gamma> M \<sigma> N x \<tau> \<Gamma>')
  have vN: "valid_ep (\<lblot>x : \<tau>\<rblot> \<Gamma>')" using mltyping_valid[OF Extn.hyps(2)] by simp
  have px: "x |\<in>| eptpvar (eptl \<Gamma>')" using vN Extn.hyps(3) by (simp add: valid_ep_ext)
  from Extn.prems obtain E where T: "T = TEnv E" and E: "E \<in> epinsts (\<lblot>x : \<sigma>\<rblot> \<Gamma>')" by auto
  from E[unfolded epinsts_ext[OF Extn.hyps(3) px]] obtain Ax E' where E_eq: "E = \<lbrace>x : Ax\<rbrace> E'"
    and xE': "x |\<notin>| edom E'" and Ax: "Ax \<in> sinsts \<sigma>" and E': "E' \<in> epinsts \<Gamma>'"
    by blast
  obtain C where C: "C \<in> sinsts \<tau>" using sinsts_nonempty by blast
  have "\<lbrace>x : C\<rbrace> E' \<in> epinsts (\<lblot>x : \<tau>\<rblot> \<Gamma>')"
    unfolding epinsts_ext[OF Extn.hyps(3) px] using xE' C E' by blast
  then have N: "qcollect \<Gamma> \<triangleright> N : TEnv (\<lbrace>x : C\<rbrace> E')" by (intro Extn.IH(2)) auto
  have M: "qcollect \<Gamma> \<triangleright> M : Ax" using Ax by (intro Extn.IH(1)) simp
  from M N xE' have "qcollect \<Gamma> \<triangleright> Extn M x N : TEnv (\<lbrace>x : Ax\<rbrace> E')" by (rule sdtyping.Extn)
  then show ?case by (simp only: T E_eq)
next
  case (Comp \<Gamma> N \<Gamma>' M \<E>)
  have v\<Gamma>': "valid_ep \<Gamma>'" using mltyping_valid[OF Comp.hyps(1)] by simp
  define X where "X = Ftv_ep \<Gamma> \<union> Ftv_ep \<Gamma>'"
  let ?E = "fresh_env_inst X \<Gamma>'"
  have le: "closure ?E (Ftv_env (qcollect \<Gamma>)) \<preceq>\<^sub>e qcollect \<Gamma>'"
    by (rule closure_fresh_inst) (simp_all add: X_def v\<Gamma>')
  have N: "qcollect \<Gamma> \<triangleright> N : TEnv ?E"
    using fresh_env_inst_epinsts[of X \<Gamma>'] by (intro Comp.IH(1)) auto
  have "qcollect \<Gamma>' \<triangleright> M : T" using Comp.prems by (rule Comp.IH(2))
  then have "closure ?E (Ftv_env (qcollect \<Gamma>)) \<triangleright> M : T"
  proof (rule Lemma_3[OF _ le])
    have "valid_env ?E" using sdtyping_valid[OF N] by simp
    then show "valid_senv (closure ?E (Ftv_env (qcollect \<Gamma>)))" by simp
    show "tail_only (closure ?E (Ftv_env (qcollect \<Gamma>)))" by (rule tail_only_closure)
  qed
  with N show ?case by (rule sdtyping.Comp)
next
  case (TypeGen \<Gamma> M \<sigma> v w)
  have T: "T \<in> sinsts (sclose1 v w \<sigma>)" using TypeGen.prems by simp
  obtain \<theta> B where \<theta>: "valid_subst \<theta>" and B: "B \<in> sinsts \<sigma>" and TB: "T = tsubst \<theta> B"
    and idX: "\<And>u. u \<in> Ftv_ep \<Gamma> \<Longrightarrow> vimg \<theta> u = var_ty u"
    using sinsts_sclose1_decomp[OF T TypeGen.hyps(3) finite_Ftv_ep TypeGen.hyps(2)] by blast
  have idle: "ssubst_env \<theta> (qcollect \<Gamma>) = qcollect \<Gamma>"
    using idX by (intro ssubst_env_idle) (auto simp: in_sdom_vimg)
  have "qcollect \<Gamma> \<triangleright> M : B" using B by (intro TypeGen.IH) simp
  then have "ssubst_env \<theta> (qcollect \<Gamma>) \<triangleright> M : tsubst \<theta> B" using \<theta> by (rule Lemma_8)
  then show ?case by (simp only: idle TB)
next
  case (TypeInst \<Gamma> M \<sigma> \<phi> w)
  have "T \<in> sinsts \<sigma>" using TypeInst.prems sinsts_spinst_subset[OF TypeInst.hyps(2), of "{w}" \<sigma>] by auto
  then show ?case by (intro TypeInst.IH) simp
next
  case (EnvGen \<Gamma> M x \<sigma> \<Gamma>' v w)
  have vN: "valid_ep (\<lblot>x : \<sigma>\<rblot> \<Gamma>')" using mltyping_valid[OF EnvGen.hyps(1)] by simp
  have px: "x |\<in>| eptpvar (eptl \<Gamma>')" using vN EnvGen.hyps(2) by (simp add: valid_ep_ext)
  from EnvGen.prems obtain E where T: "T = TEnv E" and E: "E \<in> epinsts (\<lblot>x : sclose1 v w \<sigma>\<rblot> \<Gamma>')"
    by auto
  from E[unfolded epinsts_ext[OF EnvGen.hyps(2) px]] obtain Ax E1 where E_eq: "E = \<lbrace>x : Ax\<rbrace> E1"
    and xE1: "x |\<notin>| edom E1" and Ax: "Ax \<in> sinsts (sclose1 v w \<sigma>)" and E1: "E1 \<in> epinsts \<Gamma>'"
    by blast
  have v\<Gamma>: "v \<notin> Ftv_ep \<Gamma>" and v\<Gamma>': "v \<notin> Ftv_ep \<Gamma>'" using EnvGen.hyps(3) by simp_all
  have finV: "finite (Ftv_ep \<Gamma> \<union> ftv_env E1 \<union> ftv Ax \<union> {v})" by simp
  obtain \<gamma> where \<gamma>: "\<gamma> \<notin> Ftv_ep \<Gamma> \<union> ftv_env E1 \<union> ftv Ax \<union> {v}" and ok\<gamma>: "gen_name_ok v \<gamma>"
    by (rule fresh_name[OF finV])
  have ok\<gamma>': "gen_name_ok \<gamma> v" using ok\<gamma> by (rule gen_name_ok_sym)
  let ?r = "vren v \<gamma>" and ?r' = "vren \<gamma> v"
  have vr: "valid_subst ?r" using ok\<gamma> by (rule valid_vren)
  have vr': "valid_subst ?r'" using ok\<gamma>' by (rule valid_vren)
  have r_img: "vimg ?r u = (if u = v then var_ty \<gamma> else var_ty u)" for u using ok\<gamma> by (rule vimg_vren)
  have r'_img: "vimg ?r' u = (if u = \<gamma> then var_ty v else var_ty u)" for u using ok\<gamma>' by (rule vimg_vren)
  let ?E2 = "esubst ?r E1"
  have E2: "?E2 \<in> epinsts \<Gamma>'"
  proof (rule epinsts_esubst_idle[OF vr _ E1])
    show "sdom ?r \<inter> Ftv_ep \<Gamma>' = {}" using v\<Gamma>' by (auto simp: in_sdom_vimg r_img split: if_splits)
  qed
  have xE2: "x |\<notin>| edom ?E2" using xE1 by (simp add: edom_esubst)
  have px2: "x |\<in>| pvar (erow ?E2)" by (rule fsubsetD[OF epinsts_pvar_row[OF E2] px])
  have vE2: "v \<notin> ftv_env ?E2"
  proof
    assume "v \<in> ftv_env ?E2"
    then obtain u where "u \<in> ftv_env E1" and "v \<in> ftv (vimg ?r u)" using ftv_esubst by blast
    then show False using \<gamma> by (auto simp: r_img split: if_splits)
  qed
  have fin: "finite (Ftv_ep \<Gamma> \<union> ftv_env ?E2)" by simp
  obtain \<theta> B where \<theta>: "valid_subst \<theta>" and B: "B \<in> sinsts \<sigma>" and AB: "Ax = tsubst \<theta> B"
    and idX: "\<And>u. u \<in> Ftv_ep \<Gamma> \<union> ftv_env ?E2 \<Longrightarrow> vimg \<theta> u = var_ty u"
    using sinsts_sclose1_decomp[OF Ax EnvGen.hyps(4) fin] v\<Gamma> vE2 by blast
  have "\<lbrace>x : B\<rbrace> ?E2 \<in> epinsts (\<lblot>x : \<sigma>\<rblot> \<Gamma>')"
    unfolding epinsts_ext[OF EnvGen.hyps(2) px] using xE2 B E2 by blast
  then have "qcollect \<Gamma> \<triangleright> M : TEnv (\<lbrace>x : B\<rbrace> ?E2)" by (intro EnvGen.IH) auto
  then have L1: "ssubst_env \<theta> (qcollect \<Gamma>) \<triangleright> M : tsubst \<theta> (TEnv (\<lbrace>x : B\<rbrace> ?E2))" using \<theta> by (rule Lemma_8)
  have idle1: "ssubst_env \<theta> (qcollect \<Gamma>) = qcollect \<Gamma>"
    using idX by (intro ssubst_env_idle) (auto simp: in_sdom_vimg)
  have ty1: "tsubst \<theta> (TEnv (\<lbrace>x : B\<rbrace> ?E2)) = TEnv (\<lbrace>x : Ax\<rbrace> ?E2)"
  proof -
    have "esubst \<theta> ?E2 = ?E2" using idX by (intro esubst_idle) (auto simp: in_sdom_vimg)
    then show ?thesis using esubst_ext[OF \<theta> px2] AB by simp
  qed
  have M2: "qcollect \<Gamma> \<triangleright> M : TEnv (\<lbrace>x : Ax\<rbrace> ?E2)" using L1 unfolding idle1 ty1 .
  have L2: "ssubst_env ?r' (qcollect \<Gamma>) \<triangleright> M : tsubst ?r' (TEnv (\<lbrace>x : Ax\<rbrace> ?E2))" using M2 vr' by (rule Lemma_8)
  have idle2: "ssubst_env ?r' (qcollect \<Gamma>) = qcollect \<Gamma>"
    using \<gamma> by (intro ssubst_env_idle) (auto simp: in_sdom_vimg r'_img split: if_splits)
  have ty2: "tsubst ?r' (TEnv (\<lbrace>x : Ax\<rbrace> ?E2)) = TEnv (\<lbrace>x : Ax\<rbrace> E1)"
  proof -
    have "tsubst ?r' Ax = Ax"
      using \<gamma> by (intro tsubst_idle) (auto simp: in_sdom_vimg r'_img split: if_splits)
    moreover have "esubst ?r' ?E2 = E1"
    proof -
      have "esubst ?r' ?E2 = esubst (?r \<circ>\<^sub>s ?r') E1" by (simp add: esubst_scomp)
      also have "\<dots> = esubst id_subst E1"
      proof (rule esubst_cong)
        show "sagree (?r \<circ>\<^sub>s ?r') id_subst (ftv_env E1)"
          unfolding sagree_vimg using \<gamma> by (auto simp: r_img r'_img split: if_splits)
      qed
      finally show ?thesis by simp
    qed
    ultimately show ?thesis using esubst_ext[OF vr' px2] by simp
  qed
  have "qcollect \<Gamma> \<triangleright> M : TEnv (\<lbrace>x : Ax\<rbrace> E1)" using L2 unfolding idle2 ty2 .
  then show ?case by (simp only: T E_eq)
next
  case (EnvInst \<Gamma> M x \<sigma> \<Gamma>' \<phi> w)
  have vN: "valid_ep (\<lblot>x : \<sigma>\<rblot> \<Gamma>')" using mltyping_valid[OF EnvInst.hyps(1)] by simp
  have px: "x |\<in>| eptpvar (eptl \<Gamma>')" using vN EnvInst.hyps(2) by (simp add: valid_ep_ext)
  from EnvInst.prems obtain E where T: "T = TEnv E" and E: "E \<in> epinsts (\<lblot>x : spinst \<phi> {w} \<sigma>\<rblot> \<Gamma>')"
    by auto
  from E[unfolded epinsts_ext[OF EnvInst.hyps(2) px]] obtain Ax E' where E_eq: "E = \<lbrace>x : Ax\<rbrace> E'"
    and xE': "x |\<notin>| edom E'" and Ax: "Ax \<in> sinsts (spinst \<phi> {w} \<sigma>)" and E': "E' \<in> epinsts \<Gamma>'"
    by blast
  have "Ax \<in> sinsts \<sigma>" using Ax sinsts_spinst_subset[OF EnvInst.hyps(3)] by blast
  then have "E \<in> epinsts (\<lblot>x : \<sigma>\<rblot> \<Gamma>')"
    unfolding epinsts_ext[OF EnvInst.hyps(2) px] using E_eq xE' E' by blast
  then have "qcollect \<Gamma> \<triangleright> M : TEnv E" by (intro EnvInst.IH) auto
  then show ?case by (simp only: T)
next
  case (TailGen \<Gamma> M m \<rho>)
  have vP: "valid_ep (EP m (PFree \<rho>))" using mltyping_valid[OF TailGen.hyps(1)] by simp
  from TailGen.prems obtain E where T: "T = TEnv E" and E: "E \<in> epinsts (EP m (PAll (pvar \<rho>)))"
    by auto
  from E obtain E' where t: "tail_inst_ok (pvar \<rho>) E'"
    and E1: "E \<in> epinsts_free (m ++\<^sub>f fmmap smono (ebinds E')) (erow E')"
    by (rule epinsts_PAll_E)
  have row: "erow E = erow E'" and dom: "edom E = fmdom m |\<union>| edom E'"
    using E1 by (auto simp: epinsts_free_def)
  have bs: "\<And>y \<sigma>. fmlookup (m ++\<^sub>f fmmap smono (ebinds E')) y = Some \<sigma> \<Longrightarrow>
      \<exists>A. elookup E y = Some A \<and> A \<in> sinsts \<sigma>"
    using E1 by (auto simp: epinsts_free_def)
  have \<rho>\<Gamma>: "Inr \<rho> \<notin> Ftv_ep \<Gamma>" using TailGen.hyps(2) by simp
  have \<rho>m: "Inr \<rho> \<notin> Ftv \<sigma>" if "fmlookup m y = Some \<sigma>" for y \<sigma>
    using TailGen.hyps(2) that by (auto intro: fmran'I)
  have mE': "y |\<notin>| edom E'" if "y |\<in>| fmdom m" for y
    using that vP t by (auto simp: tail_inst_ok_def)
  have finV: "finite (Ftv_ep \<Gamma> \<union> ftv_env E \<union> {Inr \<rho>})" by simp
  obtain \<gamma> where \<gamma>: "\<gamma> \<notin> Ftv_ep \<Gamma> \<union> ftv_env E \<union> {Inr \<rho>}" and ok\<gamma>: "gen_name_ok (Inr \<rho>) \<gamma>"
    by (rule fresh_name[OF finV])
  then obtain \<rho>' where \<gamma>\<rho>': "\<gamma> = Inr \<rho>'" and p\<rho>': "pvar \<rho>' = pvar \<rho>" by (cases \<gamma>) auto
  have \<rho>\<rho>': "\<rho>' \<noteq> \<rho>" using \<gamma> \<gamma>\<rho>' by auto
  let ?r = "vren (Inr \<rho>) (Inr \<rho>')"
  have okr: "gen_name_ok (Inr \<rho>) (Inr \<rho>')" using p\<rho>' by simp
  have vr: "valid_subst ?r" using okr by (rule valid_vren)
  have r_img: "vimg ?r u = (if u = Inr \<rho> then var_ty (Inr \<rho>') else var_ty u)" for u
    using okr by (rule vimg_vren)
  let ?E0 = "Env (ebinds (env_restrict (fmdom m) (esubst ?r E))) \<rho>"
  have lk0: "elookup ?E0 y = (if y |\<in>| fmdom m then map_option (tsubst ?r) (elookup E y) else None)" for y
    by (simp add: elookup_esubst)
  have E0: "?E0 \<in> epinsts (EP m (PFree \<rho>))"
    unfolding epinsts.simps epinsts_free_def
  proof (intro CollectI conjI allI impI)
    show "erow ?E0 = \<rho>" by simp
    show "edom ?E0 = fmdom m" using dom by (auto simp: edom_esubst)
    fix y \<sigma>
    assume y: "fmlookup m y = Some \<sigma>"
    have "y |\<notin>| edom E'" using mE' y by (auto intro: fmdomI)
    then have "fmlookup (m ++\<^sub>f fmmap smono (ebinds E')) y = Some \<sigma>" using y by simp
    then obtain A where A: "elookup E y = Some A" "A \<in> sinsts \<sigma>" using bs by blast
    then obtain \<psi> where \<psi>: "valid_inst \<psi>" and A\<psi>: "A = sinst \<psi> \<sigma>"
      unfolding sinsts_def by blast
    have "sdom ?r \<inter> Ftv \<sigma> = {}" using \<rho>m[OF y] by (auto simp: in_sdom_vimg r_img split: if_splits)
    then have s\<sigma>: "ssubst ?r \<sigma> = \<sigma>" by (rule ssubst_idle)
    have "tsubst ?r A = sinst (\<psi> \<circ>\<^sub>s ?r) \<sigma>" using A\<psi> sinst_ssubst[of \<psi> ?r \<sigma>] s\<sigma> by simp
    moreover have "sinst (\<psi> \<circ>\<^sub>s ?r) \<sigma> \<in> sinsts \<sigma>" using valid_inst_scomp[OF \<psi> vr] by (rule sinst_in_sinsts)
    ultimately show "\<exists>A'. elookup ?E0 y = Some A' \<and> A' \<in> sinsts \<sigma>"
      using A(1) y lk0[of y] by (auto intro: fmdomI)
  qed
  let ?\<theta> = "(TVar, \<lambda>r. if r = \<rho> then E' else if r = \<rho>' then Env fmempty \<rho> else Env fmempty r)"
  have \<theta>_img: "vimg ?\<theta> u = (if u = Inr \<rho> then TEnv E' else if u = Inr \<rho>' then var_ty (Inr \<rho>) else var_ty u)" for u
    using \<rho>\<rho>' by (cases u) auto
  have v\<theta>: "valid_subst ?\<theta>"
  proof -
    have "sdom ?\<theta> \<subseteq> {Inr \<rho>, Inr \<rho>'}" by (auto simp: in_sdom_vimg \<theta>_img split: if_splits)
    then have fin: "finite (sdom ?\<theta>)" by (rule finite_subset) simp
    have "valid_env (snd ?\<theta> r) \<and> edom (snd ?\<theta> r) |\<inter>| pvar r = {||} \<and> pvar r |\<subseteq>| pvar (erow (snd ?\<theta> r))" for r
      using t p\<rho>' by (auto simp: tail_inst_ok_def)
    then show ?thesis using fin by (simp add: valid_subst_def)
  qed
  have eqE: "esubst ?\<theta> ?E0 = E"
  proof (rule env_eqI)
    show "erow (esubst ?\<theta> ?E0) = erow E" using row by simp
    fix y
    show "elookup (esubst ?\<theta> ?E0) y = elookup E y"
    proof (cases "y |\<in>| edom E'")
      case True
      then obtain C where C: "elookup E' y = Some C"
        by (cases "elookup E' y") (simp_all add: elookup_None_iff)
      then have "fmlookup (m ++\<^sub>f fmmap smono (ebinds E')) y = Some (smono C)" using True by simp
      then have "elookup E y = Some C" using bs by fastforce
      then show ?thesis using True C by (simp add: elookup_esubst)
    next
      case False
      show ?thesis
      proof (cases "y |\<in>| fmdom m")
        case True
        then obtain A where A: "elookup E y = Some A" using dom by (cases "elookup E y") (auto simp: elookup_None_iff)
        have "ftv A \<subseteq> ftv_env E" using A by (rule ftv_elookup_subset)
        then have "sagree (?r \<circ>\<^sub>s ?\<theta>) id_subst (ftv A)"
          unfolding sagree_vimg using \<gamma> \<gamma>\<rho>' by (auto simp: r_img \<theta>_img split: if_splits)
        then have "tsubst (?r \<circ>\<^sub>s ?\<theta>) A = A" using tsubst_cong[of "?r \<circ>\<^sub>s ?\<theta>" id_subst A] by simp
        then have "tsubst ?\<theta> (tsubst ?r A) = A" by (simp add: tsubst_scomp)
        then show ?thesis using True False A lk0[of y] by (simp add: elookup_esubst)
      next
        case nm: False
        then have "y |\<notin>| edom E" using False dom by simp
        then have "elookup E y = None" by (simp add: elookup_None_iff)
        then show ?thesis using False nm lk0[of y] by (simp add: elookup_esubst)
      qed
    qed
  qed
  have "qcollect \<Gamma> \<triangleright> M : TEnv ?E0" using E0 by (intro TailGen.IH) auto
  then have L: "ssubst_env ?\<theta> (qcollect \<Gamma>) \<triangleright> M : tsubst ?\<theta> (TEnv ?E0)" using v\<theta> by (rule Lemma_8)
  have idle: "ssubst_env ?\<theta> (qcollect \<Gamma>) = qcollect \<Gamma>"
    using \<rho>\<Gamma> \<gamma> \<gamma>\<rho>' by (intro ssubst_env_idle) (auto simp: in_sdom_vimg \<theta>_img split: if_splits)
  have "qcollect \<Gamma> \<triangleright> M : TEnv E" using L unfolding idle tsubst.simps eqE .
  then show ?case by (simp only: T)
next
  case (TailInst \<Gamma> M m X E)
  from TailInst.prems obtain E1 where T: "T = TEnv E1"
    and E1: "E1 \<in> epinsts (EP (m ++\<^sub>f fmmap smono (ebinds E)) (PFree (erow E)))" by auto
  have "tail_inst_ok X E" using TailInst.hyps(2-4) by (simp add: tail_inst_ok_def)
  moreover have "E1 \<in> epinsts_free (m ++\<^sub>f fmmap smono (ebinds E)) (erow E)" using E1 by simp
  ultimately have "E1 \<in> epinsts (EP m (PAll X))" by (rule epinsts_PAll_I)
  then have "qcollect \<Gamma> \<triangleright> M : TEnv E1" by (intro TailInst.IH) auto
  then show ?case by (simp only: T)
next
  case (VarT m X y)
  have "T \<in> sinsts (SBnd 0)" using VarT.prems by simp
  then obtain \<phi> where \<phi>: "valid_inst \<phi>" and T: "T = sinst \<phi> (SBnd 0)"
    unfolding sinsts_def by blast
  have vT: "valid_ty T" using valid_instD(1)[OF \<phi>, of 0] T by simp
  obtain \<rho>1 where \<rho>1: "pvar \<rho>1 = finsert y X"
    using pvar_inverse_infinite infinite_imp_nonempty by blast
  let ?E' = "\<lbrace>y : T\<rbrace> Env fmempty \<rho>1"
  have t: "tail_inst_ok X ?E'" using VarT.hyps(3) \<rho>1 vT by (auto simp: tail_inst_ok_def)
  let ?E = "\<lbrace>y : T\<rbrace> Env (fmmap (sinst id_subst) m) \<rho>1"
  have "?E \<in> epinsts_free (m ++\<^sub>f fmmap smono (ebinds ?E')) (erow ?E')"
    unfolding epinsts_free_def
  proof (intro CollectI conjI allI impI)
    show "erow ?E = erow ?E'" by simp
    show "edom ?E = fmdom (m ++\<^sub>f fmmap smono (ebinds ?E'))" by auto
    fix z \<sigma>
    assume z: "fmlookup (m ++\<^sub>f fmmap smono (ebinds ?E')) z = Some \<sigma>"
    show "\<exists>A. elookup ?E z = Some A \<and> A \<in> sinsts \<sigma>"
    proof (cases "z = y")
      case True
      then show ?thesis using z by auto
    next
      case False
      then have "fmlookup m z = Some \<sigma>" using z by simp
      then show ?thesis using False by (auto intro: sinst_in_sinsts)
    qed
  qed
  with t have "?E \<in> epinsts (EP m (PAll X))" by (rule epinsts_PAll_I)
  then have "?E \<in> sinsts_env (qcollect (EP m (PAll X)))" by (simp only: sinsts_env_collect)
  then obtain \<phi>' where \<phi>': "valid_inst \<phi>'" and E\<phi>: "?E = sinst_env \<phi>' (qcollect (EP m (PAll X)))"
    unfolding sinsts_env_def by blast
  have lk: "elookup (sinst_env \<phi>' (qcollect (EP m (PAll X)))) y = Some T"
    unfolding E\<phi>[symmetric] by simp
  have v: "valid_senv (qcollect (EP m (PAll X)))" using VarT.hyps(1) by (simp only: valid_collect)
  have to: "tail_only (qcollect (EP m (PAll X)))" by (rule tail_only_collect)
  show ?case using v to \<phi>' lk by (rule sdtyping.Var)
next
  case (LamT x A m X M B)
  let ?f = "\<lambda>x \<sigma>. srename (\<lambda>i. prod_encode (x, i)) (collect_ren x) \<sigma>"
  have "qcollect (\<lblot>x : smono A\<rblot> (EP m (PAll (finsert x X)))) \<triangleright> M : B" by (rule LamT.IH) simp
  then have P: "SE (fmupd x (smono A) (fmmap_keys ?f m)) (TBnd (EVar (finsert x X) 0)) \<triangleright> M : B"
    by (simp add: fmmap_keys_fmupd')
  have xm: "x |\<notin>| fmdom (fmmap_keys ?f m)" using LamT.hyps(2) by simp
  have x0: "x |\<notin>| pvar (EVar X 0)" using LamT.hyps(3) by simp
  have p: "pvar (EVar (finsert x X) 0) = finsert x (pvar (EVar X 0))" by simp
  have new: "Inr (EVar (finsert x X) 0) \<notin> Btv_env (SE (fmmap_keys ?f m) (TBnd (EVar X 0)))"
  proof
    assume "Inr (EVar (finsert x X) 0) \<in> Btv_env (SE (fmmap_keys ?f m) (TBnd (EVar X 0)))"
    then have "Inr (EVar (finsert x X) 0) \<in> stail_btv (TBnd (EVar X 0)) \<or>
        (\<exists>z s. fmlookup (fmmap_keys ?f m) z = Some s \<and> Inr (EVar (finsert x X) 0) \<in> Btv s)"
      by (simp only: Btv_env_iff)
    then show False
    proof (elim disjE exE conjE)
      assume "Inr (EVar (finsert x X) 0) \<in> stail_btv (TBnd (EVar X 0))"
      then have "finsert x X = X" by simp
      with LamT.hyps(3) show False by auto
    next
      fix z s
      assume "fmlookup (fmmap_keys ?f m) z = Some s" and in_s: "Inr (EVar (finsert x X) 0) \<in> Btv s"
      then obtain \<sigma> where "s = ?f z \<sigma>" by auto
      with in_s show False by (simp only: Btv_srename Inr_in_map_sum_image) simp
    qed
  qed
  note to = tail_only_collect[of "EP m (PAll X)", unfolded qcollect.simps collect_tail.simps]
  from P xm x0 p new to have "SE (fmmap_keys ?f m) (TBnd (EVar X 0)) \<triangleright> Lam x M : A \<rightarrow> B"
    by (rule sdtyping.LamU)
  moreover have "T = A \<rightarrow> B" using LamT.prems by (simp only: uinsts_ug sinsts_smono singleton_iff)
  ultimately show ?case by simp
qed

theorem Lemma_6:
  assumes "\<Gamma> \<turnstile> M : \<A>" and "\<A> \<preceq> ug (smono A)"
  shows "qcollect \<Gamma> \<triangleright> M : A"
proof -
  have "A \<in> uinsts \<A>"
    using assms(2) by (simp add: gen_inst_def)
  with assms(1) show ?thesis by (rule Lemma_6_inst)
qed

text \<open>The claim at the beginning of Section 4.1, that the two type systems type the same
  terms: by Lemma 6 in one direction, and by Lemmas 4 and 5 in the other.\<close>

corollary typable_iff_sdtypable: "(\<exists>\<A>. \<Gamma> \<turnstile> M : \<A>) \<longleftrightarrow> (\<exists>A. qcollect \<Gamma> \<triangleright> M : A)"
proof
  assume "\<exists>\<A>. \<Gamma> \<turnstile> M : \<A>"
  then obtain \<A> where M: "\<Gamma> \<turnstile> M : \<A>" by blast
  obtain A where "A \<in> uinsts \<A>" using uinsts_nonempty by blast
  with M have "qcollect \<Gamma> \<triangleright> M : A" by (rule Lemma_6_inst)
  then show "\<exists>A. qcollect \<Gamma> \<triangleright> M : A" by blast
next
  assume "\<exists>A. qcollect \<Gamma> \<triangleright> M : A"
  then obtain A where "qcollect \<Gamma> \<triangleright> M : A" by blast
  then have "dist (qcollect \<Gamma>) \<turnstile> M : ug (smono A)" by (rule Lemma_4)
  then have "\<Gamma> \<turnstile> M : ug (smono A)" by (simp only: Lemma_5)
  then show "\<exists>\<A>. \<Gamma> \<turnstile> M : \<A>" by blast
qed

end
