theory P1_Syntax_Directed
  imports P1_Generic_Instance
begin

section \<open>The syntax-directed type system (Section 4.1)\<close>

text \<open>
  Definitions 19--22 and Lemmas 3--6 of \<^verbatim>\<open>md/4-1-revised.md\<close> (notes G21--G25), and Lemma 8 of
  \<^verbatim>\<open>md/5-3-revised.md\<close> (note G35), whose proof does not use Lemmas 4--7 and which the
  proof of Lemma 6 needs (note G25).
\<close>

subsection \<open>Basic facts about instances of schemes\<close>

text \<open>Bounded quantifiers over the range of a finite map are simplified to statements about
  its bindings (for the free variables \<open>ftv_env\<close> of environment monotypes of the base
  session).\<close>

lemma fBex_fmran_iff [simp]: "(\<exists>s|\<in>|fmran m. P s) \<longleftrightarrow> (\<exists>x s. fmlookup m x = Some s \<and> P s)"
  unfolding Bex_def fmlookup_ran_iff by blast

lemma fBall_fmran_iff [simp]: "(\<forall>s|\<in>|fmran m. P s) \<longleftrightarrow> (\<forall>x s. fmlookup m x = Some s \<longrightarrow> P s)"
  unfolding Ball_def fmlookup_ran_iff by blast

lemma valid_sinst_rev: "valid_ty (sinst f \<sigma>) \<Longrightarrow> valid_sty \<sigma>"
  and valid_sinst_env_rev: "valid_env (sinst_env f e) \<Longrightarrow> valid_senv e"
proof (induction \<sigma> and e)
  case (SE m \<rho>)
  have "valid_sty s" if "fmlookup m x = Some s" for x s
  proof -
    have "s \<in> fmran' m" using that by (rule fmran'I)
    moreover have "valid_ty (sinst f s)"
      using SE.prems that by auto
    ultimately show ?thesis by (rule SE.IH)
  qed
  moreover have "fmdom m |\<subseteq>| pvar \<rho>"
    using SE.prems by simp
  ultimately show ?case by simp
qed auto

lemma ftv_sinst: "ftv (sinst f \<sigma>) \<subseteq> sftv \<sigma> \<union> (\<Union>i \<in> sbnd \<sigma>. ftv (f i))"
  and ftv_sinst_env: "ftv_env (sinst_env f e) \<subseteq> sftv_env e \<union> (\<Union>i \<in> sbnd_env e. ftv (f i))"
proof (induction \<sigma> and e)
  case (SE m \<rho>)
  show ?case
  proof
    fix v
    assume "v \<in> ftv_env (sinst_env f (SE m \<rho>))"
    then consider "v = Inr \<rho>" | x s where "fmlookup m x = Some s" "v \<in> ftv (sinst f s)"
      by (auto simp: ftv_env_iff)
    then show "v \<in> sftv_env (SE m \<rho>) \<union> (\<Union>i \<in> sbnd_env (SE m \<rho>). ftv (f i))"
    proof cases
      case 1
      then show ?thesis by simp
    next
      case (2 x s)
      have s: "s \<in> fmran' m" using 2(1) by (rule fmran'I)
      with 2(2) SE.IH[OF s] show ?thesis by auto
    qed
  qed
qed auto

lemma sftv_sinst: "sftv \<sigma> \<subseteq> ftv (sinst f \<sigma>)"
  and sftv_sinst_env: "sftv_env e \<subseteq> ftv_env (sinst_env f e)"
proof (induction \<sigma> and e)
  case (SE m \<rho>)
  show ?case
  proof
    fix v
    assume "v \<in> sftv_env (SE m \<rho>)"
    then consider "v = Inr \<rho>" | s where "s \<in> fmran' m" "v \<in> sftv s"
      by auto
    then show "v \<in> ftv_env (sinst_env f (SE m \<rho>))"
    proof cases
      case 1
      then show ?thesis by simp
    next
      case (2 s)
      then obtain x where x: "fmlookup m x = Some s"
        by (auto simp: fmlookup_ran'_iff)
      have "v \<in> ftv (sinst f s)"
        using 2 SE.IH[OF 2(1)] by blast
      with x show ?thesis
        by (auto simp: ftv_env_iff)
    qed
  qed
qed auto

lemma gen_inst_env_shape:
  assumes "SE m' \<rho>' \<preceq>\<^sub>e SE m \<rho>"
  shows "\<rho>' = \<rho>" and "fmdom m' = fmdom m"
proof -
  obtain E where E: "E \<in> sinsts_env (SE m \<rho>)"
    using sinsts_env_nonempty by blast
  then obtain f where f: "E = sinst_env f (SE m \<rho>)"
    unfolding sinsts_env_def by blast
  from E assms have "E \<in> sinsts_env (SE m' \<rho>')"
    by (auto simp: gen_inst_env_iff)
  then obtain f' where f': "E = sinst_env f' (SE m' \<rho>')"
    unfolding sinsts_env_def by blast
  from f f' have "Env (fmmap (sinst f) m) \<rho> = Env (fmmap (sinst f') m') \<rho>'"
    by simp
  then have "fmdom (fmmap (sinst f) m) = fmdom (fmmap (sinst f') m')" and "\<rho> = \<rho>'"
    by simp_all
  then show "\<rho>' = \<rho>" and "fmdom m' = fmdom m"
    by simp_all
qed

text \<open>A free type variable of a scheme occurs in every instance, so a more general
  outermost-quantified environment type has fewer free type variables (used in the proof of
  Lemma 3, note G22).\<close>

lemma gen_inst_env_Ftv:
  assumes "e' \<preceq>\<^sub>e e"
  shows "Ftv_env e' \<subseteq> Ftv_env e"
proof
  fix \<alpha>
  assume \<alpha>: "\<alpha> \<in> Ftv_env e'"
  define f where "f = (\<lambda>_::nat. TVar (Suc \<alpha>))"
  have "sinst_env f e \<in> sinsts_env e"
    by (auto simp: sinsts_env_def f_def)
  with assms have "sinst_env f e \<in> sinsts_env e'"
    by (auto simp: gen_inst_env_iff)
  then obtain f' where "sinst_env f e = sinst_env f' e'"
    unfolding sinsts_env_def by blast
  moreover have "Inl \<alpha> \<in> ftv_env (sinst_env f' e')"
    using \<alpha> sftv_sinst_env[of e' f'] by auto
  ultimately have "Inl \<alpha> \<in> ftv_env (sinst_env f e)" by simp
  then have "Inl \<alpha> \<in> sftv_env e \<union> (\<Union>i \<in> sbnd_env e. ftv (f i))"
    using ftv_sinst_env by blast
  then show "\<alpha> \<in> Ftv_env e"
    by (auto simp: f_def split: if_splits)
qed

subsection \<open>Definition 19: the closure\<close>

text \<open>\<open>closure H F\<close> is \<open>\<forall>(H, \<E>)\<close> for \<open>F = Ftv(\<E>)\<close>: the general type variables of the environment
  monotype \<open>H\<close> that are not in \<open>F\<close> and occur in the type of only one binding of \<open>H\<close> are
  quantified (note G21).  The first argument is an environment monotype, as in all uses in
  the paper.  A quantified variable \<open>\<alpha>\<close> becomes the index \<open>\<alpha>\<close> itself.\<close>

definition clos_vars :: "envty \<Rightarrow> tvar set \<Rightarrow> tvar set" where
  "clos_vars H F = {\<alpha>. \<alpha> \<notin> F \<and> (\<exists>!x. \<exists>A. elookup H x = Some A \<and> Inl \<alpha> \<in> ftv A)}"

definition clos_map :: "envty \<Rightarrow> tvar set \<Rightarrow> tvar \<rightharpoonup> nat" where
  "clos_map H F = (\<lambda>\<alpha>. if \<alpha> \<in> clos_vars H F then Some \<alpha> else None)"

definition closure :: "envty \<Rightarrow> tvar set \<Rightarrow> senv" where
  "closure H F = sclose_map_env (clos_map H F) (smono_env H)"

lemmas Definition_19 = clos_vars_def clos_map_def closure_def

lemma clos_vars_mono: "F' \<subseteq> F \<Longrightarrow> clos_vars H F \<subseteq> clos_vars H F'"
  by (auto simp: clos_vars_def)

lemma clos_vars_Ftv: "\<alpha> \<in> clos_vars H F \<Longrightarrow> Inl \<alpha> \<in> ftv_env H"
  by (cases H) (auto simp: clos_vars_def ftv_env_iff)

lemma finite_clos_vars [simp]: "finite (clos_vars H F)"
proof (rule finite_subset)
  show "clos_vars H F \<subseteq> {\<alpha>. Inl \<alpha> \<in> ftv_env H}"
    using clos_vars_Ftv by blast
  have "finite (ftv_env H)"
    using finite_sftv_env[of "smono_env H"] by simp
  then have "finite (Inl -` ftv_env H)"
    by (rule finite_vimageI) simp
  moreover have "{\<alpha>. Inl \<alpha> \<in> ftv_env H} = Inl -` ftv_env H"
    by auto
  ultimately show "finite {\<alpha>. Inl \<alpha> \<in> ftv_env H}"
    by simp
qed

lemma valid_closure [simp]: "valid_senv (closure H F) \<longleftrightarrow> valid_env H"
  by (simp add: closure_def)

lemma Ftv_closure: "Ftv_env (closure H F) = {\<alpha>. Inl \<alpha> \<in> ftv_env H} - clos_vars H F"
  by (auto simp: closure_def clos_map_def Ftv_env_smono split: if_splits)

text \<open>The instances of the closure are the substitution instances of \<open>H\<close> on the quantified
  type variables.\<close>

definition qsubst :: "tvar set \<Rightarrow> (nat \<Rightarrow> ty) \<Rightarrow> subst" where
  "qsubst Q f = (\<lambda>\<beta>. if \<beta> \<in> Q then f \<beta> else TVar \<beta>, \<lambda>\<rho>. Env fmempty \<rho>)"

lemma map_subst_clos_map: "map_subst (clos_map H F) f = qsubst (clos_vars H F) f"
  by (auto simp: map_subst_def clos_map_def qsubst_def fun_eq_iff)

lemma sinst_env_closure: "sinst_env f (closure H F) = esubst (qsubst (clos_vars H F) f) H"
  by (simp add: closure_def sinst_env_sclose_map_ssubst map_subst_clos_map)

lemma valid_qsubst: "(\<And>i. valid_ty (f i)) \<Longrightarrow> finite Q \<Longrightarrow> valid_subst (qsubst Q f)"
proof -
  assume f: "\<And>i. valid_ty (f i)" and Q: "finite Q"
  have "valid_subst (\<lambda>\<beta>. if \<beta> \<in> Q then f \<beta> else TVar \<beta>, snd id_subst)"
    by (rule valid_subst_fst[OF valid_id_subst _ Q]) (simp_all add: f id_subst_def)
  then show ?thesis by (simp add: qsubst_def id_subst_def)
qed

lemma sinsts_env_closure:
  "sinsts_env (closure H F) = {esubst (qsubst (clos_vars H F) f) H |f. \<forall>i. valid_ty (f i)}"
  by (auto simp: sinsts_env_def sinst_env_closure)

text \<open>More quantified variables give more instances: the closure with fewer avoided variables
  is more general.\<close>

lemma qsubst_mono_inst:
  assumes "Q \<subseteq> Q'"
  shows "qsubst Q f = qsubst Q' (\<lambda>\<beta>. if \<beta> \<in> Q then f \<beta> else TVar \<beta>)"
  using assms by (auto simp: qsubst_def fun_eq_iff)

lemma closure_gen_inst_mono:
  assumes "F' \<subseteq> F"
  shows "closure H F' \<preceq>\<^sub>e closure H F"
  unfolding gen_inst_env_iff sinsts_env_closure
proof
  fix E
  assume "E \<in> {esubst (qsubst (clos_vars H F) f) H |f. \<forall>i. valid_ty (f i)}"
  then obtain f where f: "\<forall>i. valid_ty (f i)" and E: "E = esubst (qsubst (clos_vars H F) f) H"
    by blast
  let ?f = "\<lambda>\<beta>. if \<beta> \<in> clos_vars H F then f \<beta> else TVar \<beta>"
  have "E = esubst (qsubst (clos_vars H F') ?f) H"
    using E qsubst_mono_inst[OF clos_vars_mono[OF assms], of H f] by simp
  moreover have "\<forall>i. valid_ty (?f i)"
    using f by simp
  ultimately show "E \<in> {esubst (qsubst (clos_vars H F') f) H |f. \<forall>i. valid_ty (f i)}"
    by blast
qed


subsection \<open>Definition 20: the syntax-directed type system\<close>

text \<open>\<open>\<epsilon> \<triangleright> M : A\<close> has an outermost-quantified environment type \<open>\<epsilon>\<close> (a scheme \<open>SE m \<rho>\<close>) and a
  general monotype \<open>A\<close> (note G22 for the symbol).  In rule Var an instance of the binding of
  \<open>x\<close> is taken (\<open>A[\<alpha>\<^sub>1 := A\<^sub>1, \<dots>]\<close> is \<open>sinst f\<close>), and in rule Id an instance of \<open>\<epsilon>\<close>.  In rule
  Lam, the premise \<open>\<forall>\<alpha>\<^sub>1\<dots>\<forall>\<alpha>\<^sub>n.{x : A}E\<close> has the monotype \<open>A\<close> without indices, which is the
  side condition \<open>\<alpha>\<^sub>1, \<dots>, \<alpha>\<^sub>n \<notin> Ftv(A)\<close>, and the scheme \<open>c\<close> of \<open>x\<close> in the conclusion is any
  well-formed scheme (the monotype \<open>C\<close> of the paper, in which the \<open>\<alpha>\<^sub>i\<close> may occur).  In rule
  Comp the second premise has the closure \<open>\<forall>(H, \<epsilon>)\<close>.  The context of rules Var and Id and
  the instances are well formed (note G22); so are all contexts and types of derivable
  judgements (\<open>sdtyping_valid\<close>).\<close>

inductive sdtyping :: "senv \<Rightarrow> trm \<Rightarrow> ty \<Rightarrow> bool"  ("_ \<triangleright> _ : _" [51, 51, 51] 50) where
  Var: "fmlookup m x = Some \<sigma> \<Longrightarrow> valid_senv (SE m \<rho>) \<Longrightarrow> \<forall>i. valid_ty (f i) \<Longrightarrow>
    SE m \<rho> \<triangleright> Var x : sinst f \<sigma>"
| Lam: "SE (fmupd x (smono A) m) \<rho> \<triangleright> M : B \<Longrightarrow> valid_sty c \<Longrightarrow> SE (fmupd x c m) \<rho> \<triangleright> Lam x M : A \<rightarrow> B"
| App: "\<epsilon> \<triangleright> M : A \<rightarrow> B \<Longrightarrow> \<epsilon> \<triangleright> N : A \<Longrightarrow> \<epsilon> \<triangleright> App M N : B"
| Id: "valid_senv \<epsilon> \<Longrightarrow> \<forall>i. valid_ty (f i) \<Longrightarrow> \<epsilon> \<triangleright> Id : TEnv (sinst_env f \<epsilon>)"
| Comp: "\<epsilon> \<triangleright> N : TEnv H \<Longrightarrow> closure H (Ftv_env \<epsilon>) \<triangleright> M : A \<Longrightarrow> \<epsilon> \<triangleright> Comp M N : A"
| Extn: "\<epsilon> \<triangleright> M : A \<Longrightarrow> \<epsilon> \<triangleright> N : TEnv (\<lbrace>x : C\<rbrace> H) \<Longrightarrow> x |\<notin>| edom H \<Longrightarrow>
    \<epsilon> \<triangleright> Extn M x N : TEnv (\<lbrace>x : A\<rbrace> H)"

lemmas Definition_20 = sdtyping.intros

lemma sdtyping_valid: "\<epsilon> \<triangleright> M : A \<Longrightarrow> valid_senv \<epsilon> \<and> valid_ty A"
proof (induction rule: sdtyping.induct)
  case (Var m x \<sigma> \<rho> f)
  then have "valid_sty \<sigma>" by auto
  with Var show ?case by (simp add: valid_sinst)
next
  case (Lam x A m \<rho> M B c)
  then show ?case by (auto split: if_splits)
next
  case (Id \<epsilon> f)
  then show ?case by (simp add: valid_sinst_env)
next
  case (Extn \<epsilon> M A N x C H)
  then show ?case by (simp add: valid_env_ext)
qed auto

subsection \<open>Lemma 3\<close>

text \<open>The proof is by induction on the derivation.  For rule Comp it uses that a more general
  context has fewer free type variables, so that its closure quantifies more type variables
  (note G22).  For rule Lam no renaming of the quantified variables is needed: in a scheme,
  the free type variables of \<open>A\<close> and the indices are different.\<close>

lemma gen_inst_env_inst:
  assumes "e' \<preceq>\<^sub>e e" and "\<forall>i. valid_ty (f i)"
  obtains f' where "\<forall>i. valid_ty (f' i)" and "sinst_env f' e' = sinst_env f e"
proof -
  have "sinst_env f e \<in> sinsts_env e"
    using assms(2) by (auto simp: sinsts_env_def)
  with assms(1) have "sinst_env f e \<in> sinsts_env e'"
    by (auto simp: gen_inst_env_iff)
  then obtain f' where "\<forall>i. valid_ty (f' i)" and "sinst_env f e = sinst_env f' e'"
    unfolding sinsts_env_def by blast
  then show ?thesis
    by (intro that) simp_all
qed

theorem Lemma_3: "\<epsilon> \<triangleright> M : A \<Longrightarrow> \<epsilon>' \<preceq>\<^sub>e \<epsilon> \<Longrightarrow> \<epsilon>' \<triangleright> M : A"
proof (induction arbitrary: \<epsilon>' rule: sdtyping.induct)
  case (Var m x \<sigma> \<rho> f)
  obtain m' \<rho>' where \<epsilon>': "\<epsilon>' = SE m' \<rho>'" by (cases \<epsilon>')
  obtain f' where f': "\<forall>i. valid_ty (f' i)" and eq: "sinst_env f' \<epsilon>' = sinst_env f (SE m \<rho>)"
    using gen_inst_env_inst[OF Var.prems Var.hyps(3)] by blast
  have eqm: "fmmap (sinst f') m' = fmmap (sinst f) m" and "\<rho>' = \<rho>"
    using eq \<epsilon>' by simp_all
  have "fmlookup (fmmap (sinst f') m') x = Some (sinst f \<sigma>)"
    using eqm Var.hyps(1) by simp
  then obtain \<sigma>' where \<sigma>': "fmlookup m' x = Some \<sigma>'" and inst: "sinst f' \<sigma>' = sinst f \<sigma>"
    by auto
  have "valid_env (sinst_env f (SE m \<rho>))"
    using Var.hyps by (intro valid_sinst_env) auto
  then have "valid_env (sinst_env f' \<epsilon>')"
    using eq by simp
  then have "valid_senv \<epsilon>'"
    by (rule valid_sinst_env_rev)
  then have "\<epsilon>' \<triangleright> Var x : sinst f' \<sigma>'"
    using \<epsilon>' \<sigma>' f' by (auto intro: sdtyping.Var)
  with inst show ?case by simp
next
  case (Lam x A m \<rho> M B c)
  obtain m'' \<rho>' where \<epsilon>': "\<epsilon>' = SE m'' \<rho>'" by (cases \<epsilon>')
  have \<rho>': "\<rho>' = \<rho>" and dom: "fmdom m'' = fmdom (fmupd x c m)"
    using gen_inst_env_shape[OF Lam.prems[unfolded \<epsilon>']] by simp_all
  then have "x |\<in>| fmdom m''"
    by simp
  then obtain c' where c': "fmlookup m'' x = Some c'"
    by (auto simp: fmlookup_dom_iff)
  have m'': "fmupd x c' m'' = m''"
    using c' by (intro fmap_ext) auto
  have le: "SE (fmupd x (smono A) m'') \<rho> \<preceq>\<^sub>e SE (fmupd x (smono A) m) \<rho>"
    unfolding gen_inst_env_iff
  proof
    fix E
    assume "E \<in> sinsts_env (SE (fmupd x (smono A) m) \<rho>)"
    then obtain f where f: "\<forall>i. valid_ty (f i)" and E: "E = sinst_env f (SE (fmupd x (smono A) m) \<rho>)"
      unfolding sinsts_env_def by blast
    obtain f' where f': "\<forall>i. valid_ty (f' i)" and eq: "sinst_env f' \<epsilon>' = sinst_env f (SE (fmupd x c m) \<rho>)"
      using gen_inst_env_inst[OF Lam.prems f] by blast
    have eqm: "fmmap (sinst f') m'' = fmmap (sinst f) (fmupd x c m)"
      using eq \<epsilon>' by simp
    have "sinst_env f' (SE (fmupd x (smono A) m'') \<rho>) = E"
    proof -
      have "fmmap (sinst f') (fmupd x (smono A) m'') = fmmap (sinst f) (fmupd x (smono A) m)"
      proof (rule fmap_ext)
        fix y
        show "fmlookup (fmmap (sinst f') (fmupd x (smono A) m'')) y =
            fmlookup (fmmap (sinst f) (fmupd x (smono A) m)) y"
        proof (cases "y = x")
          case False
          have "fmlookup (fmmap (sinst f') m'') y = fmlookup (fmmap (sinst f) (fmupd x c m)) y"
            using eqm by simp
          with False show ?thesis by simp
        qed simp
      qed
      then show ?thesis using E by simp
    qed
    with f' show "E \<in> sinsts_env (SE (fmupd x (smono A) m'') \<rho>)"
      unfolding sinsts_env_def by blast
  qed
  have "SE (fmupd x (smono A) m'') \<rho> \<triangleright> M : B"
    using le by (rule Lam.IH)
  moreover have "valid_sty c'"
  proof -
    have "valid_senv \<epsilon>'"
    proof -
      let ?f = "\<lambda>_::nat. TVar 0"
      have f: "\<forall>i. valid_ty (?f i)" by simp
      obtain f' where eq: "sinst_env f' \<epsilon>' = sinst_env ?f (SE (fmupd x c m) \<rho>)"
        using gen_inst_env_inst[OF Lam.prems f] by blast
      have "valid_senv (SE (fmupd x c m) \<rho>)"
        using sdtyping_valid[OF Lam.hyps(1)] Lam.hyps(2) by (auto split: if_splits)
      then have "valid_env (sinst_env ?f (SE (fmupd x c m) \<rho>))"
        using f by (intro valid_sinst_env) auto
      with eq have "valid_env (sinst_env f' \<epsilon>')" by simp
      then show ?thesis by (rule valid_sinst_env_rev)
    qed
    then show ?thesis using \<epsilon>' c' by auto
  qed
  ultimately have "SE (fmupd x c' m'') \<rho> \<triangleright> Lam x M : A \<rightarrow> B"
    by (rule sdtyping.Lam)
  then show ?case using \<epsilon>' \<rho>' m'' by simp
next
  case (App \<epsilon> M A B N)
  then show ?case by (blast intro: sdtyping.App)
next
  case (Id \<epsilon> f)
  obtain f' where f': "\<forall>i. valid_ty (f' i)" and eq: "sinst_env f' \<epsilon>' = sinst_env f \<epsilon>"
    using gen_inst_env_inst[OF Id.prems Id.hyps(2)] by blast
  have "valid_env (sinst_env f \<epsilon>)"
    using Id.hyps by (intro valid_sinst_env) auto
  then have "valid_env (sinst_env f' \<epsilon>')"
    using eq by simp
  then have "valid_senv \<epsilon>'"
    by (rule valid_sinst_env_rev)
  then have "\<epsilon>' \<triangleright> Id : TEnv (sinst_env f' \<epsilon>')"
    using f' by (rule sdtyping.Id)
  with eq show ?case by simp
next
  case (Comp \<epsilon> N H M A)
  have "\<epsilon>' \<triangleright> N : TEnv H"
    using Comp.prems by (rule Comp.IH(1))
  moreover have "closure H (Ftv_env \<epsilon>') \<triangleright> M : A"
  proof (rule Comp.IH(2))
    show "closure H (Ftv_env \<epsilon>') \<preceq>\<^sub>e closure H (Ftv_env \<epsilon>)"
      using gen_inst_env_Ftv[OF Comp.prems] by (rule closure_gen_inst_mono)
  qed
  ultimately show ?case by (rule sdtyping.Comp)
next
  case (Extn \<epsilon> M A N x C H)
  then show ?case by (blast intro: sdtyping.Extn)
qed


subsection \<open>Definition 21: quantifier distribution\<close>

text \<open>In an environment polytype each binding has its own quantifiers, so distributing the
  outermost quantifiers of \<open>\<forall>\<alpha>\<^sub>1\<dots>\<forall>\<alpha>\<^sub>m.E\<close> over the bindings is reading the scheme \<open>SE m \<rho>\<close> as
  the environment polytype \<open>EP m \<rho>\<close>: the binding of \<open>x\<^sub>i\<close> quantifies exactly the indices that
  occur in it (\<open>{\<alpha>\<^sub>1, \<dots>, \<alpha>\<^sub>m} \<inter> Ftv(A\<^sub>i)\<close>).\<close>

primrec dist :: "senv \<Rightarrow> envpoly" where
  "dist (SE m \<rho>) = EP m \<rho>"

lemmas Definition_21 = dist.simps

lemma valid_dist [simp]: "valid_ep (dist \<epsilon>) \<longleftrightarrow> valid_senv \<epsilon>"
  by (cases \<epsilon>) simp

lemma Ftv_dist [simp]: "Ftv_ep (dist \<epsilon>) = Ftv_env \<epsilon>"
  by (cases \<epsilon>) simp

text \<open>The example after Definition 21:
  \<open>dist(\<forall>\<alpha>.\<forall>\<beta>.\<forall>\<gamma>.{x : \<alpha> \<rightarrow> \<alpha>}{y : \<alpha> \<rightarrow> \<beta>}\<rho>) = {x : \<forall>\<alpha>.\<alpha> \<rightarrow> \<alpha>}{y : \<forall>\<alpha>.\<forall>\<beta>.\<alpha> \<rightarrow> \<beta>}\<rho>\<close> (\<open>\<alpha>\<close>, \<open>\<beta>\<close> are the
  indices 0 and 1, and the vacuous \<open>\<forall>\<gamma>\<close> is not represented).\<close>

lemma example_4_1_dist:
  "dist (SE (fmupd x (SFun (SBnd 0) (SBnd 0)) (fmupd y (SFun (SBnd 0) (SBnd 1)) fmempty)) \<rho>) =
    \<lblot>x : SFun (SBnd 0) (SBnd 0)\<rblot> \<lblot>y : SFun (SBnd 0) (SBnd 1)\<rblot> EP fmempty \<rho>"
  by simp

subsection \<open>Lemma 4\<close>

text \<open>The cases Var and Id instantiate the quantified indices by rules TypeInst and EnvInst
  (\<open>mltyping_TypeInst_all\<close>, \<open>mltyping_EnvInst_all\<close>); in case Id the environment polytype
  obtained is an environment monotype, which is the general monotype of the claim (note
  G23).  Case Comp closes the variables quantified by the closure with rule EnvGen
  (\<open>mltyping_EnvGen_all\<close>): each of them occurs in the type of one binding only and not in
  the context (notes G21, G23).\<close>

lemma fmupd_fmdrop_same [simp]: "fmupd x v (fmdrop x m) = fmupd x v m"
  by (rule fmap_ext) simp

lemma fmmap_keys_fmempty [simp]: "fmmap_keys f fmempty = fmempty"
  by (rule fmap_ext) simp

lemma ep_mono_sinst_env:
  "ep_mono (sinst_env f (SE m \<rho>)) = EP (fmmap_keys (\<lambda>x \<sigma>. smono (sinst f \<sigma>)) m) \<rho>"
proof -
  have "fmmap smono (fmmap (sinst f) m) = fmmap_keys (\<lambda>x \<sigma>. smono (sinst f \<sigma>)) m"
    by (rule fmap_ext) (simp add: option.map_comp o_def)
  then show ?thesis by simp
qed

lemma dist_closure:
  "dist (closure H F) = EP (fmmap_keys (\<lambda>x \<sigma>. sclose_map (clos_map H F) \<sigma>) (fmmap smono (ebinds H))) (erow H)"
proof (cases H)
  case (Env h \<rho>)
  have "fmmap (sclose_map (clos_map H F)) (fmmap smono h) =
      fmmap_keys (\<lambda>x \<sigma>. sclose_map (clos_map H F) \<sigma>) (fmmap smono h)"
    by (rule fmap_ext) simp
  then show ?thesis
    using Env by (simp add: closure_def)
qed

theorem Lemma_4: "\<epsilon> \<triangleright> M : A \<Longrightarrow> dist \<epsilon> \<turnstile> M : ug (smono A)"
proof (induction rule: sdtyping.induct)
  case (Var m x \<sigma> \<rho> f)
  have "EP m \<rho> = \<lblot>x : \<sigma>\<rblot> (EP (fmdrop x m) \<rho>)"
    using Var.hyps(1) by (rule ep_split_lookup)
  moreover have "\<lblot>x : \<sigma>\<rblot> (EP (fmdrop x m) \<rho>) \<turnstile> Var x : ug \<sigma>"
  proof (rule mltyping.Var)
    show "valid_ep (\<lblot>x : \<sigma>\<rblot> EP (fmdrop x m) \<rho>)"
      using Var.hyps(2) ep_split_lookup[OF Var.hyps(1), of \<rho>] by simp
  qed simp
  ultimately have "EP m \<rho> \<turnstile> Var x : ug \<sigma>" by simp
  then have "EP m \<rho> \<turnstile> Var x : ug (smono (sinst f \<sigma>))"
    using Var.hyps(3) by (intro mltyping_TypeInst_all) simp_all
  then show ?case by simp
next
  case (Lam x A m \<rho> M B c)
  have "\<lblot>x : smono A\<rblot> (EP (fmdrop x m) \<rho>) \<turnstile> M : ug (smono B)"
    using Lam.IH by (simp add: ep_upd_drop)
  then have "\<lblot>x : c\<rblot> (EP (fmdrop x m) \<rho>) \<turnstile> Lam x M : ug (smono (A \<rightarrow> B))"
    using Lam.hyps(2) by (intro mltyping.Lam) simp_all
  then show ?case by (simp add: ep_upd_drop)
next
  case (App \<epsilon> M A B N)
  then show ?case by (intro mltyping.App)
next
  case (Id \<epsilon> f)
  obtain m \<rho> where \<epsilon>: "\<epsilon> = SE m \<rho>" by (cases \<epsilon>)
  have "dist \<epsilon> \<turnstile> Id : UEnv (dist \<epsilon>)"
    using Id.hyps(1) by (intro mltyping.Id) simp
  then have "EP m \<rho> \<turnstile> Id : UEnv (EP (fmmap_keys (\<lambda>x \<sigma>. smono (sinst f \<sigma>)) m) \<rho>)"
    using Id.hyps(2) \<epsilon> by (intro mltyping_EnvInst_all) simp_all
  then show ?case
    using \<epsilon> by (simp only: dist.simps smono.simps ug_smono_env ep_mono_sinst_env)
next
  case (Comp \<epsilon> N H M A)
  let ?g = "clos_map H (Ftv_env \<epsilon>)"
  have N: "dist \<epsilon> \<turnstile> N : UEnv (EP (fmmap smono (ebinds H)) (erow H))"
    using Comp.IH(1) by (simp add: ep_mono_def)
  have "dist \<epsilon> \<turnstile> N : UEnv (EP (fmmap_keys (\<lambda>x \<sigma>. sclose_map ?g \<sigma>) (fmmap smono (ebinds H))) (erow H))"
    using N
  proof (rule mltyping_EnvGen_all)
    fix x \<sigma>
    assume "fmlookup (fmmap smono (ebinds H)) x = Some \<sigma>"
    show "inj_on ?g (dom ?g \<inter> Ftv \<sigma>)"
      by (auto simp: clos_map_def inj_on_def split: if_splits)
  next
    fix x \<sigma> \<alpha>
    assume x: "fmlookup (fmmap smono (ebinds H)) x = Some \<sigma>" and \<alpha>: "\<alpha> \<in> dom ?g" "\<alpha> \<in> Ftv \<sigma>"
    from x obtain B where B: "elookup H x = Some B" "\<sigma> = smono B"
      by auto
    from \<alpha>(1) have Q: "\<alpha> \<in> clos_vars H (Ftv_env \<epsilon>)"
      by (auto simp: clos_map_def split: if_splits)
    then have notF: "\<alpha> \<notin> Ftv_env \<epsilon>" and uniq: "\<exists>!y. \<exists>A. elookup H y = Some A \<and> Inl \<alpha> \<in> ftv A"
      by (simp_all add: clos_vars_def)
    have inB: "Inl \<alpha> \<in> ftv B"
      using \<alpha>(2) B by (simp add: Ftv_smono)
    have "\<alpha> \<notin> Ftv \<tau>" if "y \<noteq> x" "fmlookup (fmmap smono (ebinds H)) y = Some \<tau>" for y \<tau>
    proof
      assume "\<alpha> \<in> Ftv \<tau>"
      moreover from that(2) obtain C where "elookup H y = Some C" "\<tau> = smono C"
        by auto
      ultimately have "elookup H y = Some C \<and> Inl \<alpha> \<in> ftv C"
        by (simp add: Ftv_smono)
      with uniq B inB that(1) show False by blast
    qed
    with notF show "\<alpha> \<notin> Ftv_ep (dist \<epsilon>) \<and>
        (\<forall>y \<tau>. y \<noteq> x \<longrightarrow> fmlookup (fmmap smono (ebinds H)) y = Some \<tau> \<longrightarrow> \<alpha> \<notin> Ftv \<tau>)"
      by simp
  next
    fix x \<sigma> \<alpha> i
    assume "fmlookup (fmmap smono (ebinds H)) x = Some \<sigma>"
    then show "i \<notin> sbnd \<sigma>" by auto
  qed
  then have "dist \<epsilon> \<turnstile> N : UEnv (dist (closure H (Ftv_env \<epsilon>)))"
    by (simp only: dist_closure)
  with Comp.IH(2) show ?case
    by (intro mltyping.Comp)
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
  must rename them apart (note G24): the index \<open>i\<close> of the binding of \<open>x\<close> becomes the index
  \<open>prod_encode (x, i)\<close>.  The renamed indices of different bindings are different, and the
  free type variables are not touched, so no quantifier captures a free type variable.

  The function collect of the paper is \<open>qcollect\<close> (quantifier collection), to keep it apart
  from the constant \<open>BNF_Def.collect\<close>, whose short name \<open>Main\<close> hides.  The names of the facts
  keep the word collect.\<close>

primrec qcollect :: "envpoly \<Rightarrow> senv" where
  "qcollect (EP m \<rho>) = SE (fmmap_keys (\<lambda>x \<sigma>. srename (\<lambda>i. prod_encode (x, i)) \<sigma>) m) \<rho>"

lemmas Definition_22 = qcollect.simps

lemma valid_collect [simp]: "valid_senv (qcollect \<Gamma>) \<longleftrightarrow> valid_ep \<Gamma>"
  by (cases \<Gamma>) auto

lemma Ftv_collect [simp]: "Ftv_env (qcollect \<Gamma>) = Ftv_ep \<Gamma>"
proof (cases \<Gamma>)
  case (EP m \<rho>)
  have "\<alpha> \<in> Ftv_env (qcollect \<Gamma>) \<longleftrightarrow> \<alpha> \<in> Ftv_ep \<Gamma>" for \<alpha>
  proof
    assume "\<alpha> \<in> Ftv_env (qcollect \<Gamma>)"
    then obtain x s where "fmlookup m x = Some s" "\<alpha> \<in> Ftv s"
      using EP by (auto simp: fmlookup_ran'_iff)
    then show "\<alpha> \<in> Ftv_ep \<Gamma>"
      using EP by (auto intro: fmran'I)
  next
    assume "\<alpha> \<in> Ftv_ep \<Gamma>"
    then obtain x s where lk: "fmlookup m x = Some s" and a: "\<alpha> \<in> Ftv s"
      using EP by (auto simp: fmlookup_ran'_iff)
    let ?s = "srename (\<lambda>i. prod_encode (x, i)) s"
    have "fmlookup (fmmap_keys (\<lambda>x \<sigma>. srename (\<lambda>i. prod_encode (x, i)) \<sigma>) m) x = Some ?s"
      using lk by simp
    then have "?s \<in> fmran' (fmmap_keys (\<lambda>x \<sigma>. srename (\<lambda>i. prod_encode (x, i)) \<sigma>) m)"
      by (rule fmran'I)
    moreover have "\<alpha> \<in> Ftv ?s" using a by simp
    ultimately show "\<alpha> \<in> Ftv_env (qcollect \<Gamma>)"
      using EP by (simp only: qcollect.simps Ftv_env_SE) blast
  qed
  then show ?thesis by blast
qed

text \<open>The example after Definition 22: for \<open>\<epsilon> = \<forall>\<alpha>.{x : \<alpha> \<rightarrow> \<alpha>}{y : \<alpha> \<rightarrow> \<alpha>}\<rho>\<close>,
  \<open>collect(dist(\<epsilon>))\<close> is \<open>\<forall>\<alpha>\<^sub>1.\<forall>\<alpha>\<^sub>2.{x : \<alpha>\<^sub>1 \<rightarrow> \<alpha>\<^sub>1}{y : \<alpha>\<^sub>2 \<rightarrow> \<alpha>\<^sub>2}\<rho>\<close>, which is more general than \<open>\<epsilon>\<close>
  but not equivalent to it (for \<open>x \<noteq> y\<close> in \<open>PVar(\<rho>)\<close>).\<close>

lemma example_4_1_collect_dist:
  fixes x y :: var and \<rho> :: evar
  assumes xy: "x \<noteq> y"
  defines "\<epsilon> \<equiv> SE (fmupd x (SFun (SBnd 0) (SBnd 0)) (fmupd y (SFun (SBnd 0) (SBnd 0)) fmempty)) \<rho>"
  shows "qcollect (dist \<epsilon>) \<preceq>\<^sub>e \<epsilon>" and "\<not> \<epsilon> \<preceq>\<^sub>e qcollect (dist \<epsilon>)"
proof -
  let ?i = "prod_encode (x, 0)" and ?j = "prod_encode (y, 0)"
  have ij: "?i \<noteq> ?j"
    using xy by simp
  have cd: "qcollect (dist \<epsilon>) = SE (fmupd x (SFun (SBnd ?i) (SBnd ?i)) (fmupd y (SFun (SBnd ?j) (SBnd ?j)) fmempty)) \<rho>"
    unfolding \<epsilon>_def by (simp add: fmmap_keys_fmupd')
  have inst_\<epsilon>: "sinst_env f \<epsilon> = Env (fmupd x (f 0 \<rightarrow> f 0) (fmupd y (f 0 \<rightarrow> f 0) fmempty)) \<rho>" for f
    unfolding \<epsilon>_def by (simp add: fmmap_fmupd)
  have inst_cd: "sinst_env f (qcollect (dist \<epsilon>)) =
      Env (fmupd x (f ?i \<rightarrow> f ?i) (fmupd y (f ?j \<rightarrow> f ?j) fmempty)) \<rho>" for f
    unfolding cd by (simp add: fmmap_fmupd)
  show "qcollect (dist \<epsilon>) \<preceq>\<^sub>e \<epsilon>"
    unfolding gen_inst_env_iff
  proof
    fix E
    assume "E \<in> sinsts_env \<epsilon>"
    then obtain f where f: "\<forall>i. valid_ty (f i)" and E: "E = sinst_env f \<epsilon>"
      unfolding sinsts_env_def by blast
    have "E = sinst_env (\<lambda>_. f 0) (qcollect (dist \<epsilon>))"
      using E by (simp add: inst_\<epsilon> inst_cd)
    with f show "E \<in> sinsts_env (qcollect (dist \<epsilon>))"
      unfolding sinsts_env_def by blast
  qed
  show "\<not> \<epsilon> \<preceq>\<^sub>e qcollect (dist \<epsilon>)"
  proof
    assume le: "\<epsilon> \<preceq>\<^sub>e qcollect (dist \<epsilon>)"
    let ?f = "\<lambda>k. if k = ?i then TVar 0 else TVar 1"
    have "sinst_env ?f (qcollect (dist \<epsilon>)) \<in> sinsts_env (qcollect (dist \<epsilon>))"
      unfolding sinsts_env_def by auto
    with le have "sinst_env ?f (qcollect (dist \<epsilon>)) \<in> sinsts_env \<epsilon>"
      by (auto simp: gen_inst_env_iff)
    then obtain f where "sinst_env ?f (qcollect (dist \<epsilon>)) = sinst_env f \<epsilon>"
      unfolding sinsts_env_def by blast
    then have "Env (fmupd x (TVar 0 \<rightarrow> TVar 0) (fmupd y (TVar 1 \<rightarrow> TVar 1) fmempty)) \<rho> =
        Env (fmupd x (f 0 \<rightarrow> f 0) (fmupd y (f 0 \<rightarrow> f 0) fmempty)) \<rho>"
      using ij by (simp add: inst_\<epsilon> inst_cd)
    then have "fmlookup (fmupd x (TVar 0 \<rightarrow> TVar 0) (fmupd y (TVar 1 \<rightarrow> TVar 1) fmempty)) x =
        fmlookup (fmupd x (f 0 \<rightarrow> f 0) (fmupd y (f 0 \<rightarrow> f 0) fmempty)) x"
      and "fmlookup (fmupd x (TVar 0 \<rightarrow> TVar 0) (fmupd y (TVar 1 \<rightarrow> TVar 1) fmempty)) y =
        fmlookup (fmupd x (f 0 \<rightarrow> f 0) (fmupd y (f 0 \<rightarrow> f 0) fmempty)) y"
      by simp_all
    with xy have "TVar 0 = f 0" and "TVar 1 = f 0"
      by simp_all
    then have "TVar 0 = TVar (Suc 0)"
      by simp
    then show False by simp
  qed
qed

subsection \<open>Lemma 5\<close>

text \<open>\<open>dist(collect(\<Gamma>))\<close> is \<open>\<Gamma>\<close> with the indices of each binding renamed injectively, that is,
  \<open>\<Gamma>\<close> up to renaming of bound type variables (note G24; vacuous quantifiers are not
  represented).  Such a renaming does not change the \<open>\<turnstile>\<close>-judgements with the environment
  polytype as the context (\<open>mltyping_ctx_rename_iff\<close>), as the added sentence of Lemma 5
  says.\<close>

lemma dist_collect: "dist (qcollect \<Gamma>) = ep_rename (\<lambda>x i. prod_encode (x, i)) \<Gamma>"
  by (cases \<Gamma>) (simp add: ep_rename_def)

lemma inj_prod_encode_Pair: "inj_on (\<lambda>i. prod_encode (x, i)) S"
  by (rule inj_onI) simp

theorem Lemma_5: "dist (qcollect \<Gamma>) \<turnstile> M : \<E> \<longleftrightarrow> \<Gamma> \<turnstile> M : \<E>"
  unfolding dist_collect by (rule mltyping_ctx_rename_iff) (rule inj_prod_encode_Pair)


subsection \<open>Lemma 8: the substitution lemma for \<open>\<triangleright>\<close>\<close>

text \<open>Lemma 8 of Section 5.3 (note G35).  Its proof does not use Lemmas 4--7, and the proof of
  Lemma 6 uses it (note G25), so it is proved here.  The case of environment composition
  renames the type variables quantified by the closure to fresh ones before the substitution
  (\<open>\<theta>' = [\<alpha>\<^sub>i := \<beta>\<^sub>i]\<theta>\<close>); the closure of the substituted type quantifies at least the fresh
  variables, which is enough by Lemma 3 (the equation (12) of the paper is weakened to
  \<open>\<le>\<close>, note G35).\<close>

lemma finite_svar [simp]: "finite (svar \<theta>) \<longleftrightarrow> finite (sdom \<theta>)"
proof
  assume "finite (sdom \<theta>)"
  then show "finite (svar \<theta>)"
    using finite_sftv[of "smono (vimg \<theta> _)"] by (auto simp: svar_def)
qed (auto simp: svar_def)

lemma finite_Inl_vimage: "finite V \<Longrightarrow> finite {\<alpha>. Inl \<alpha> \<in> V}"
  using finite_vimageI[of V Inl] by (simp add: vimage_def)

lemma sinst_ssubst_sclose_smono:
  "sinst f (ssubst \<theta> (sclose_map g (smono B))) =
    tsubst (\<lambda>\<beta>. case g \<beta> of Some i \<Rightarrow> f i | None \<Rightarrow> fst \<theta> \<beta>, snd \<theta>) B"
  and sinst_env_ssubst_sclose_smono:
  "sinst_env f (ssubst_env \<theta> (sclose_map_env g (smono_env E))) =
    esubst (\<lambda>\<beta>. case g \<beta> of Some i \<Rightarrow> f i | None \<Rightarrow> fst \<theta> \<beta>, snd \<theta>) E"
proof (induction B and E)
  case (TVar \<beta>)
  then show ?case by (simp split: option.split)
next
  case (Env m \<rho>)
  have "fmmap (\<lambda>A. sinst f (ssubst \<theta> (sclose_map g (smono A)))) m =
      fmmap (tsubst (\<lambda>\<beta>. case g \<beta> of Some i \<Rightarrow> f i | None \<Rightarrow> fst \<theta> \<beta>, snd \<theta>)) m"
  proof (rule fmap.map_cong0)
    fix A
    assume "A \<in> fmran' m"
    then show "sinst f (ssubst \<theta> (sclose_map g (smono A))) =
        tsubst (\<lambda>\<beta>. case g \<beta> of Some i \<Rightarrow> f i | None \<Rightarrow> fst \<theta> \<beta>, snd \<theta>) A"
      by (rule Env.IH)
  qed
  moreover have "fmmap (\<lambda>A. sinst f (smono A)) n = n" for n :: "(var, ty) fmap"
    by (rule fmap.map_ident_strong) simp
  ultimately show ?case
    by (simp add: fmap.map_comp o_def)
qed simp_all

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

text \<open>For a valid substitution and a valid type, the images of the variables of the type
  occur in the substituted type (no binding added by the substitution hides one of the
  type).\<close>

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

text \<open>The renaming of the quantified variables to fresh ones keeps the free variables of the
  context and makes each fresh variable occur in one binding only.\<close>

definition ren_subst :: "tvar set \<Rightarrow> (tvar \<Rightarrow> tvar) \<Rightarrow> subst \<Rightarrow> subst" where
  "ren_subst Q \<pi> \<theta> = (\<lambda>\<beta>. if \<beta> \<in> Q then TVar (\<pi> \<beta>) else fst \<theta> \<beta>, snd \<theta>)"

lemma fst_ren_subst [simp]: "fst (ren_subst Q \<pi> \<theta>) \<beta> = (if \<beta> \<in> Q then TVar (\<pi> \<beta>) else fst \<theta> \<beta>)"
  and snd_ren_subst [simp]: "snd (ren_subst Q \<pi> \<theta>) = snd \<theta>"
  by (simp_all add: ren_subst_def)

lemma valid_ren_subst: "valid_subst \<theta> \<Longrightarrow> finite Q \<Longrightarrow> valid_subst (ren_subst Q \<pi> \<theta>)"
  unfolding ren_subst_def by (rule valid_subst_fst[where S = Q]) (simp_all add: valid_substD(1))

lemma elookup_esubst_Env_valid:
  assumes \<theta>: "valid_subst \<theta>" and H: "valid_env (Env h \<rho>)"
  shows "elookup (esubst \<theta> (Env h \<rho>)) y =
    (case fmlookup h y of Some C \<Rightarrow> Some (tsubst \<theta> C) | None \<Rightarrow> elookup (snd \<theta> \<rho>) y)"
proof (cases "fmlookup h y")
  case (Some C)
  have "y |\<in>| pvar \<rho>" using H Some by (auto intro: fmdomI)
  then have "elookup (snd \<theta> \<rho>) y = None"
    by (rule elookup_subst_none[OF \<theta>])
  then have "y |\<notin>| edom (snd \<theta> \<rho>)"
    by (simp add: elookup_None_iff)
  then show ?thesis
    using Some by simp
next
  case None
  show ?thesis
  proof (cases "y |\<in>| edom (snd \<theta> \<rho>)")
    case True
    then show ?thesis using None by simp
  next
    case False
    then have "elookup (snd \<theta> \<rho>) y = None" by (simp add: elookup_None_iff)
    then show ?thesis using None False by simp
  qed
qed

lemma closure_ren_subst:
  assumes \<theta>: "valid_subst \<theta>" and H: "valid_env H"
    and Q_def: "Q = clos_vars H F" and inj: "inj \<pi>"
    and fresh: "\<And>\<beta>. \<pi> \<beta> \<notin> X"
    and X: "{\<alpha>. Inl \<alpha> \<in> ftv_env H} \<subseteq> X" "{\<alpha>. Inl \<alpha> \<in> svar \<theta>} \<subseteq> X" "F' \<subseteq> X"
  shows "\<pi> ` Q \<subseteq> clos_vars (esubst (ren_subst Q \<pi> \<theta>) H) F'"
proof
  fix \<gamma>
  assume "\<gamma> \<in> \<pi> ` Q"
  then obtain \<beta> where \<beta>Q: "\<beta> \<in> Q" and \<gamma>: "\<gamma> = \<pi> \<beta>" by blast
  let ?\<theta>' = "ren_subst Q \<pi> \<theta>"
  have v': "valid_subst ?\<theta>'"
    using \<theta> Q_def by (simp add: valid_ren_subst)
  obtain h \<rho> where Hdef: "H = Env h \<rho>" by (cases H)
  have \<gamma>X: "\<gamma> \<notin> X"
    using fresh[of \<beta>] \<gamma> by simp
  from \<beta>Q have "\<exists>!x. \<exists>A. elookup H x = Some A \<and> Inl \<beta> \<in> ftv A"
    by (simp add: Q_def clos_vars_def)
  then obtain x where x: "\<exists>A. elookup H x = Some A \<and> Inl \<beta> \<in> ftv A"
    and uniq: "\<And>y. (\<exists>A. elookup H y = Some A \<and> Inl \<beta> \<in> ftv A) \<Longrightarrow> y = x"
    by (elim ex1E) blast
  from x obtain B where hx: "fmlookup h x = Some B" and \<beta>B: "Inl \<beta> \<in> ftv B"
    using Hdef by auto
  have H'_lookup: "elookup (esubst ?\<theta>' H) y =
      (case fmlookup h y of Some C \<Rightarrow> Some (tsubst ?\<theta>' C) | None \<Rightarrow> elookup (snd \<theta> \<rho>) y)" for y
  proof (cases "fmlookup h y")
    case None
    then show ?thesis
      using elookup_esubst_Env_valid[OF v', of h \<rho> y] H Hdef by simp
  next
    case (Some C)
    then show ?thesis
      using elookup_esubst_Env_valid[OF v', of h \<rho> y] H Hdef by simp
  qed
  have vB: "valid_ty B" using H Hdef hx by auto
  have "ftv (vimg ?\<theta>' (Inl \<beta>)) \<subseteq> ftv (tsubst ?\<theta>' B)"
    using ftv_vimg_tsubst[OF v' vB \<beta>B] .
  then have in_x: "Inl \<gamma> \<in> ftv (tsubst ?\<theta>' B)"
    using \<beta>Q \<gamma> by simp
  have x_lk: "elookup (esubst ?\<theta>' H) x = Some (tsubst ?\<theta>' B)"
    using hx by (simp add: H'_lookup)
  have not_other: "Inl \<gamma> \<notin> ftv C'" if yx: "y \<noteq> x" and yl: "elookup (esubst ?\<theta>' H) y = Some C'" for y C'
  proof
    assume in_y: "Inl \<gamma> \<in> ftv C'"
    show False
    proof (cases "fmlookup h y")
      case (Some C)
      with yl have C': "C' = tsubst ?\<theta>' C"
        by (simp add: H'_lookup)
      with in_y obtain v where v: "v \<in> ftv C" and vg: "Inl \<gamma> \<in> ftv (vimg ?\<theta>' v)"
        using ftv_tsubst by blast
      show False
      proof (cases v)
        case (Inl \<delta>)
        show False
        proof (cases "\<delta> \<in> Q")
          case True
          with vg Inl have "\<gamma> = \<pi> \<delta>"
            by simp
          with \<gamma> inj have "\<delta> = \<beta>" by (simp add: inj_eq)
          with v Inl Some Hdef have "\<exists>A. elookup H y = Some A \<and> Inl \<beta> \<in> ftv A"
            by auto
          with uniq yx show False by blast
        next
          case False
          with vg Inl have g: "Inl \<gamma> \<in> ftv (fst \<theta> \<delta>)"
            using False by simp
          show False
          proof (cases "Inl \<delta> \<in> sdom \<theta>")
            case True
            then have "ftv (fst \<theta> \<delta>) \<subseteq> svar \<theta>"
              using ftv_vimg_subset_svar[of "Inl \<delta>" \<theta>] by simp
            with g have "Inl \<gamma> \<in> svar \<theta>" by (rule subsetD[rotated])
            with X(2) \<gamma>X show False by auto
          next
            case False
            then have "fst \<theta> \<delta> = TVar \<delta>" by (simp add: in_sdom_iff)
            with g have "\<gamma> = \<delta>" by simp
            moreover have "Inl \<delta> \<in> ftv_env H"
              using v Inl Some Hdef by (auto simp only: ftv_env_iff)
            ultimately show False using X(1) \<gamma>X by auto
          qed
        qed
      next
        case (Inr \<sigma>)
        with vg have g: "Inl \<gamma> \<in> ftv_env (snd \<theta> \<sigma>)"
          by simp
        show False
        proof (cases "Inr \<sigma> \<in> sdom \<theta>")
          case True
          then have "ftv (vimg \<theta> (Inr \<sigma>)) \<subseteq> svar \<theta>"
            by (rule ftv_vimg_subset_svar)
          with g have "Inl \<gamma> \<in> svar \<theta>" by auto
          with X(2) \<gamma>X show False by auto
        next
          case False
          then have "snd \<theta> \<sigma> = Env fmempty \<sigma>" by (simp add: in_sdom_iff)
          with g show False by simp
        qed
      qed
    next
      case None
      with yl have lk: "elookup (snd \<theta> \<rho>) y = Some C'"
        by (simp add: H'_lookup)
      then have "ftv C' \<subseteq> ftv (vimg \<theta> (Inr \<rho>))"
        using ftv_elookup_subset by simp
      moreover have "Inr \<rho> \<in> sdom \<theta>"
        using lk by (auto simp: in_sdom_iff)
      then have "ftv (vimg \<theta> (Inr \<rho>)) \<subseteq> svar \<theta>"
        by (rule ftv_vimg_subset_svar)
      ultimately have "Inl \<gamma> \<in> svar \<theta>"
        using in_y by blast
      with X(2) \<gamma>X show False by auto
    qed
  qed
  have "\<exists>!y. \<exists>A. elookup (esubst ?\<theta>' H) y = Some A \<and> Inl \<gamma> \<in> ftv A"
  proof (rule ex1I)
    show "\<exists>A. elookup (esubst ?\<theta>' H) x = Some A \<and> Inl \<gamma> \<in> ftv A"
      using x_lk in_x by blast
  next
    fix y
    assume "\<exists>A. elookup (esubst ?\<theta>' H) y = Some A \<and> Inl \<gamma> \<in> ftv A"
    then obtain C' where "elookup (esubst ?\<theta>' H) y = Some C'" "Inl \<gamma> \<in> ftv C'" by blast
    then show "y = x" using not_other by blast
  qed
  moreover have "\<gamma> \<notin> F'"
    using X(3) \<gamma>X by blast
  ultimately show "\<gamma> \<in> clos_vars (esubst ?\<theta>' H) F'"
    by (simp add: clos_vars_def)
qed

text \<open>Renaming the type variables quantified by a closure to fresh ones gives a closure that
  is at least as general, also with another finite set \<open>F'\<close> of avoided variables, since the
  fresh variables avoid \<open>F'\<close> (formalization only; used for Lemma 8 and in the proof of
  Lemma 7).\<close>

lemma closure_ren_le:
  assumes \<theta>: "valid_subst \<theta>" and H: "valid_env H" and F': "finite F'"
  obtains \<theta>' where "valid_subst \<theta>'" and "\<forall>\<beta>. \<beta> \<notin> clos_vars H F \<longrightarrow> fst \<theta>' \<beta> = fst \<theta> \<beta>"
    and "snd \<theta>' = snd \<theta>" and "closure (esubst \<theta>' H) F' \<preceq>\<^sub>e ssubst_env \<theta> (closure H F)"
proof -
  let ?Q = "clos_vars H F"
  define X where "X = F' \<union> {\<alpha>. Inl \<alpha> \<in> ftv_env H} \<union> {\<alpha>. Inl \<alpha> \<in> svar \<theta>}"
  have finX: "finite X"
  proof -
    have "finite (ftv_env H)" using finite_sftv_env[of "smono_env H"] by simp
    moreover have "finite (svar \<theta>)" using \<theta> by (simp add: valid_substD(5))
    ultimately show ?thesis using F' by (simp add: X_def finite_Inl_vimage)
  qed
  define \<pi> where "\<pi> = fresh_tvar X"
  have fresh: "\<pi> \<beta> \<notin> X" for \<beta>
    unfolding \<pi>_def using finX by (rule fresh_tvar_notin)
  have inj\<pi>: "inj \<pi>" by (simp add: \<pi>_def inj_fresh_tvar)
  let ?\<theta>' = "ren_subst ?Q \<pi> \<theta>"
  have v': "valid_subst ?\<theta>'"
    using \<theta> by (simp add: valid_ren_subst)
  let ?H' = "esubst ?\<theta>' H"
  have F'X: "F' \<subseteq> X"
    by (auto simp: X_def)
  have Q': "\<pi> ` ?Q \<subseteq> clos_vars ?H' F'"
    using \<theta> H refl inj\<pi> fresh by (rule closure_ren_subst) (use F'X in \<open>auto simp: X_def\<close>)
  have le: "closure ?H' F' \<preceq>\<^sub>e ssubst_env \<theta> (closure H F)"
    unfolding gen_inst_env_iff
  proof
    fix E
    assume "E \<in> sinsts_env (ssubst_env \<theta> (closure H F))"
    then obtain f where f: "\<forall>i. valid_ty (f i)" and E: "E = sinst_env f (ssubst_env \<theta> (closure H F))"
      unfolding sinsts_env_def by blast
    let ?\<theta>f = "(\<lambda>\<beta>. case clos_map H F \<beta> of Some i \<Rightarrow> f i | None \<Rightarrow> fst \<theta> \<beta>, snd \<theta>)"
    have E1: "E = esubst ?\<theta>f H"
      using E by (simp add: closure_def sinst_env_ssubst_sclose_smono)
    let ?f' = "\<lambda>\<gamma>. if \<gamma> \<in> \<pi> ` ?Q then f (inv \<pi> \<gamma>) else TVar \<gamma>"
    let ?q = "qsubst (clos_vars ?H' F') ?f'"
    have E2: "sinst_env ?f' (closure ?H' F') = esubst (?\<theta>' \<circ>\<^sub>s ?q) H"
      by (simp add: sinst_env_closure esubst_scomp)
    have idle: "tsubst ?q T = T" if "\<And>\<gamma>. Inl \<gamma> \<in> ftv T \<Longrightarrow> \<gamma> \<notin> \<pi> ` ?Q" for T
    proof -
      have "sagree ?q id_subst (ftv T)"
        using that by (auto simp: sagree_def qsubst_def id_subst_def)
      then show ?thesis using tsubst_cong[of ?q id_subst T] by simp
    qed
    have idle_env: "esubst ?q T = T" if "\<And>\<gamma>. Inl \<gamma> \<in> ftv_env T \<Longrightarrow> \<gamma> \<notin> \<pi> ` ?Q" for T
    proof -
      have "sagree ?q id_subst (ftv_env T)"
        using that by (auto simp: sagree_def qsubst_def id_subst_def)
      then show ?thesis using esubst_cong[of ?q id_subst T] by simp
    qed
    have "esubst (?\<theta>' \<circ>\<^sub>s ?q) H = esubst ?\<theta>f H"
    proof (rule esubst_cong)
      show "sagree (?\<theta>' \<circ>\<^sub>s ?q) ?\<theta>f (ftv_env H)"
        unfolding sagree_def
      proof (intro conjI allI impI)
        fix \<beta>
        assume \<beta>H: "Inl \<beta> \<in> ftv_env H"
        show "fst (?\<theta>' \<circ>\<^sub>s ?q) \<beta> = fst ?\<theta>f \<beta>"
        proof (cases "\<beta> \<in> ?Q")
          case True
          then have "\<pi> \<beta> \<in> clos_vars ?H' F'" using Q' by blast
          then show ?thesis
            using True inj\<pi> by (simp add: qsubst_def clos_map_def)
        next
          case False
          have "\<gamma> \<notin> \<pi> ` ?Q" if "Inl \<gamma> \<in> ftv (fst \<theta> \<beta>)" for \<gamma>
          proof (cases "Inl \<beta> \<in> sdom \<theta>")
            case True
            then have "ftv (fst \<theta> \<beta>) \<subseteq> svar \<theta>"
              using ftv_vimg_subset_svar[of "Inl \<beta>" \<theta>] by simp
            with that fresh show ?thesis by (auto simp: X_def)
          next
            case False
            then have "fst \<theta> \<beta> = TVar \<beta>" by (simp add: in_sdom_iff)
            with that \<beta>H fresh show ?thesis by (auto simp: X_def)
          qed
          then have "tsubst ?q (fst \<theta> \<beta>) = fst \<theta> \<beta>"
            by (intro idle) blast
          with False show ?thesis
            by (simp add: clos_map_def)
        qed
      next
        fix \<rho>
        assume "Inr \<rho> \<in> ftv_env H"
        have "\<gamma> \<notin> \<pi> ` ?Q" if "Inl \<gamma> \<in> ftv_env (snd \<theta> \<rho>)" for \<gamma>
        proof (cases "Inr \<rho> \<in> sdom \<theta>")
          case True
          then have "ftv (vimg \<theta> (Inr \<rho>)) \<subseteq> svar \<theta>"
            by (rule ftv_vimg_subset_svar)
          with that fresh show ?thesis by (auto simp: X_def)
        next
          case False
          then have "snd \<theta> \<rho> = Env fmempty \<rho>" by (simp add: in_sdom_iff)
          with that show ?thesis by simp
        qed
        then have "esubst ?q (snd \<theta> \<rho>) = snd \<theta> \<rho>"
          by (intro idle_env) blast
        then show "snd (?\<theta>' \<circ>\<^sub>s ?q) \<rho> = snd ?\<theta>f \<rho>"
          by simp
      qed
    qed
    then have "E = sinst_env ?f' (closure ?H' F')"
      using E1 E2 by simp
    moreover have "\<forall>i. valid_ty (?f' i)"
      using f by simp
    ultimately show "E \<in> sinsts_env (closure ?H' F')"
      unfolding sinsts_env_def by blast
  qed
  have agree: "\<forall>\<beta>. \<beta> \<notin> ?Q \<longrightarrow> fst ?\<theta>' \<beta> = fst \<theta> \<beta>"
    by simp
  have sn: "snd ?\<theta>' = snd \<theta>" by simp
  show ?thesis by (rule that[OF v' agree sn le])
qed

lemma Lemma_8_Comp_le:
  assumes \<theta>: "valid_subst \<theta>" and H: "valid_env H"
  obtains \<theta>' where "valid_subst \<theta>'" and "ssubst_env \<theta>' \<epsilon> = ssubst_env \<theta> \<epsilon>"
    and "closure (esubst \<theta>' H) (Ftv_env (ssubst_env \<theta> \<epsilon>)) \<preceq>\<^sub>e ssubst_env \<theta> (closure H (Ftv_env \<epsilon>))"
proof -
  obtain \<theta>' where v': "valid_subst \<theta>'"
    and agree: "\<forall>\<beta>. \<beta> \<notin> clos_vars H (Ftv_env \<epsilon>) \<longrightarrow> fst \<theta>' \<beta> = fst \<theta> \<beta>"
    and sn: "snd \<theta>' = snd \<theta>"
    and le: "closure (esubst \<theta>' H) (Ftv_env (ssubst_env \<theta> \<epsilon>)) \<preceq>\<^sub>e ssubst_env \<theta> (closure H (Ftv_env \<epsilon>))"
    by (rule closure_ren_le[OF \<theta> H finite_Ftv_env])
  have "ssubst_env \<theta>' \<epsilon> = ssubst_env \<theta> \<epsilon>"
  proof (rule ssubst_env_cong)
    show "sagree \<theta>' \<theta> (sftv_env \<epsilon>)"
      unfolding sagree_def
    proof (intro conjI allI impI)
      fix \<alpha>
      assume "Inl \<alpha> \<in> sftv_env \<epsilon>"
      then have "\<alpha> \<notin> clos_vars H (Ftv_env \<epsilon>)" by (simp add: clos_vars_def)
      then show "fst \<theta>' \<alpha> = fst \<theta> \<alpha>" using agree by blast
    next
      fix r
      assume "Inr r \<in> sftv_env \<epsilon>"
      show "snd \<theta>' r = snd \<theta> r" using sn by simp
    qed
  qed
  with v' le show ?thesis by (intro that)
qed

theorem Lemma_8: "\<epsilon> \<triangleright> M : A \<Longrightarrow> valid_subst \<theta> \<Longrightarrow> ssubst_env \<theta> \<epsilon> \<triangleright> M : tsubst \<theta> A"
proof -
  assume "\<epsilon> \<triangleright> M : A"
  then have "\<forall>\<theta>. valid_subst \<theta> \<longrightarrow> ssubst_env \<theta> \<epsilon> \<triangleright> M : tsubst \<theta> A"
  proof (induction rule: sdtyping.induct)
    case (Var m x \<sigma> \<rho> f)
    show ?case
    proof (intro allI impI)
      fix \<theta>
      assume \<theta>: "valid_subst \<theta>"
      have "x |\<in>| pvar \<rho>"
        using Var.hyps(1,2) by (auto intro: fmdomI)
      then have none: "elookup (snd \<theta> \<rho>) x = None"
        by (rule elookup_subst_none[OF \<theta>])
      let ?m = "fmmap (ssubst \<theta>) m ++\<^sub>f fmmap smono (ebinds (snd \<theta> \<rho>))"
      have lk: "fmlookup ?m x = Some (ssubst \<theta> \<sigma>)"
        unfolding fmlookup_ssubst_binds using none Var.hyps(1) by simp
      have "valid_senv (SE ?m (erow (snd \<theta> \<rho>)))"
        using valid_ssubst_env[OF \<theta> Var.hyps(2)] by simp
      then have "SE ?m (erow (snd \<theta> \<rho>)) \<triangleright> Var x : sinst (\<lambda>i. tsubst \<theta> (f i)) (ssubst \<theta> \<sigma>)"
        using lk Var.hyps(3) \<theta> by (intro sdtyping.Var) (simp_all add: valid_tsubst)
      then show "ssubst_env \<theta> (SE m \<rho>) \<triangleright> Var x : tsubst \<theta> (sinst f \<sigma>)"
        by (simp add: sinst_ssubst)
    qed
  next
    case (Lam x A m \<rho> M B c)
    show ?case
    proof (intro allI impI)
      fix \<theta>
      assume \<theta>: "valid_subst \<theta>"
      have "valid_senv (SE (fmupd x (smono A) m) \<rho>)"
        using sdtyping_valid[OF Lam.hyps(1)] by simp
      then have "x |\<in>| pvar \<rho>" by auto
      then have none: "x |\<notin>| edom (snd \<theta> \<rho>)"
        using valid_substD(3)[OF \<theta>, of \<rho>] by auto
      let ?m = "fmmap (ssubst \<theta>) m ++\<^sub>f fmmap smono (ebinds (snd \<theta> \<rho>))"
      have eq: "ssubst_env \<theta> (SE (fmupd x s m) \<rho>) = SE (fmupd x (ssubst \<theta> s) ?m) (erow (snd \<theta> \<rho>))" for s
        using none by (simp add: fmmap_fmupd fmupd_fmadd_notin)
      have "ssubst_env \<theta> (SE (fmupd x (smono A) m) \<rho>) \<triangleright> M : tsubst \<theta> B"
        using Lam.IH \<theta> by blast
      then have "SE (fmupd x (smono (tsubst \<theta> A)) ?m) (erow (snd \<theta> \<rho>)) \<triangleright> M : tsubst \<theta> B"
        using eq[of "smono A"] by simp
      then have "SE (fmupd x (ssubst \<theta> c) ?m) (erow (snd \<theta> \<rho>)) \<triangleright> Lam x M : tsubst \<theta> A \<rightarrow> tsubst \<theta> B"
        using Lam.hyps(2) \<theta> by (intro sdtyping.Lam) (simp_all add: valid_ssubst)
      then show "ssubst_env \<theta> (SE (fmupd x c m) \<rho>) \<triangleright> Lam x M : tsubst \<theta> (A \<rightarrow> B)"
        using eq[of c] by simp
    qed
  next
    case (App \<epsilon> M A B N)
    show ?case
    proof (intro allI impI)
      fix \<theta>
      assume \<theta>: "valid_subst \<theta>"
      have "ssubst_env \<theta> \<epsilon> \<triangleright> M : tsubst \<theta> (A \<rightarrow> B)"
        using App.IH(1) \<theta> by blast
      then have "ssubst_env \<theta> \<epsilon> \<triangleright> M : tsubst \<theta> A \<rightarrow> tsubst \<theta> B"
        by simp
      moreover have "ssubst_env \<theta> \<epsilon> \<triangleright> N : tsubst \<theta> A"
        using App.IH(2) \<theta> by blast
      ultimately show "ssubst_env \<theta> \<epsilon> \<triangleright> App M N : tsubst \<theta> B"
        by (rule sdtyping.App)
    qed
  next
    case (Id \<epsilon> f)
    show ?case
    proof (intro allI impI)
      fix \<theta>
      assume \<theta>: "valid_subst \<theta>"
      have "ssubst_env \<theta> \<epsilon> \<triangleright> Id : TEnv (sinst_env (\<lambda>i. tsubst \<theta> (f i)) (ssubst_env \<theta> \<epsilon>))"
        using Id.hyps \<theta> by (intro sdtyping.Id) (simp_all add: valid_ssubst_env valid_tsubst)
      then show "ssubst_env \<theta> \<epsilon> \<triangleright> Id : tsubst \<theta> (TEnv (sinst_env f \<epsilon>))"
        by (simp add: sinst_env_ssubst)
    qed
  next
    case (Extn \<epsilon> M A N x C H)
    show ?case
    proof (intro allI impI)
      fix \<theta>
      assume \<theta>: "valid_subst \<theta>"
      have "valid_ty (TEnv (\<lbrace>x : C\<rbrace> H))"
        using sdtyping_valid[OF Extn.hyps(2)] by simp
      then have px: "x |\<in>| pvar (erow H)"
        using Extn.hyps(3) by (simp add: valid_env_ext)
      have "ssubst_env \<theta> \<epsilon> \<triangleright> N : tsubst \<theta> (TEnv (\<lbrace>x : C\<rbrace> H))"
        using Extn.IH(2) \<theta> by blast
      then have "ssubst_env \<theta> \<epsilon> \<triangleright> N : TEnv (\<lbrace>x : tsubst \<theta> C\<rbrace> esubst \<theta> H)"
        using esubst_ext[OF \<theta> px] by simp
      moreover have "x |\<notin>| edom (esubst \<theta> H)"
        using Extn.hyps(3) valid_substD(3)[OF \<theta>, of "erow H"] px by (auto simp: edom_esubst)
      moreover have "ssubst_env \<theta> \<epsilon> \<triangleright> M : tsubst \<theta> A"
        using Extn.IH(1) \<theta> by blast
      ultimately have "ssubst_env \<theta> \<epsilon> \<triangleright> Extn M x N : TEnv (\<lbrace>x : tsubst \<theta> A\<rbrace> esubst \<theta> H)"
        by (intro sdtyping.Extn)
      then show "ssubst_env \<theta> \<epsilon> \<triangleright> Extn M x N : tsubst \<theta> (TEnv (\<lbrace>x : A\<rbrace> H))"
        using esubst_ext[OF \<theta> px] by simp
    qed
  next
    case (Comp \<epsilon> N H M A)
    show ?case
    proof (intro allI impI)
      fix \<theta>
      assume \<theta>: "valid_subst \<theta>"
      have H: "valid_env H"
        using sdtyping_valid[OF Comp.hyps(1)] by simp
      obtain \<theta>' where v': "valid_subst \<theta>'" and agree: "ssubst_env \<theta>' \<epsilon> = ssubst_env \<theta> \<epsilon>"
        and le: "closure (esubst \<theta>' H) (Ftv_env (ssubst_env \<theta> \<epsilon>)) \<preceq>\<^sub>e ssubst_env \<theta> (closure H (Ftv_env \<epsilon>))"
        using Lemma_8_Comp_le[OF \<theta> H] by blast
      have "ssubst_env \<theta>' \<epsilon> \<triangleright> N : tsubst \<theta>' (TEnv H)"
        using Comp.IH(1) v' by blast
      then have "ssubst_env \<theta> \<epsilon> \<triangleright> N : TEnv (esubst \<theta>' H)"
        using agree by simp
      moreover have "ssubst_env \<theta> (closure H (Ftv_env \<epsilon>)) \<triangleright> M : tsubst \<theta> A"
        using Comp.IH(2) \<theta> by blast
      then have "closure (esubst \<theta>' H) (Ftv_env (ssubst_env \<theta> \<epsilon>)) \<triangleright> M : tsubst \<theta> A"
        using le by (rule Lemma_3)
      ultimately show "ssubst_env \<theta> \<epsilon> \<triangleright> Comp M N : tsubst \<theta> A"
        by (rule sdtyping.Comp)
    qed
  qed
  then show "valid_subst \<theta> \<Longrightarrow> ssubst_env \<theta> \<epsilon> \<triangleright> M : tsubst \<theta> A" by blast
qed


subsection \<open>Lemma 6\<close>

text \<open>The instances of \<open>collect(\<Gamma>)\<close> are exactly those of \<open>\<Gamma>\<close>, because collect renames the
  quantifiers of the bindings apart (note G24).\<close>

lemma eplookup_epdom: "eplookup \<Gamma> y = Some \<tau> \<Longrightarrow> y |\<in>| epdom \<Gamma>"
  by (cases \<Gamma>) (auto intro: fmdomI)

lemma epdom_eplookup: "y |\<in>| epdom \<Gamma> \<Longrightarrow> \<exists>\<tau>. eplookup \<Gamma> y = Some \<tau>"
  by (cases \<Gamma>) (auto simp: fmlookup_dom_iff)

lemma sinst_env_collect:
  "sinst_env f (qcollect (EP m \<rho>)) = Env (fmmap_keys (\<lambda>x \<sigma>. sinst (\<lambda>i. f (prod_encode (x, i))) \<sigma>) m) \<rho>"
proof -
  have "fmmap (sinst f) (fmmap_keys (\<lambda>x \<sigma>. srename (\<lambda>i. prod_encode (x, i)) \<sigma>) m) =
      fmmap_keys (\<lambda>x \<sigma>. sinst (\<lambda>i. f (prod_encode (x, i))) \<sigma>) m"
    by (rule fmap_ext) (simp add: sinst_srename option.map_comp o_def)
  then show ?thesis by simp
qed

lemma epinsts_binding:
  assumes "E \<in> epinsts \<Gamma>" and "eplookup \<Gamma> x = Some \<sigma>"
  obtains A where "elookup E x = Some A" and "A \<in> sinsts \<sigma>"
proof -
  have "\<forall>y \<tau>. eplookup \<Gamma> y = Some \<tau> \<longrightarrow> (\<exists>A. elookup E y = Some A \<and> A \<in> sinsts \<tau>)"
    using assms(1) by (simp add: epinsts_def)
  with assms(2) have "\<exists>A. elookup E x = Some A \<and> A \<in> sinsts \<sigma>"
    by blast
  with that show ?thesis by blast
qed

lemma epinsts_None:
  assumes "E \<in> epinsts \<Gamma>" and "eplookup \<Gamma> x = None"
  shows "elookup E x = None"
proof -
  have "x |\<notin>| epdom \<Gamma>"
    using assms(2) epdom_eplookup by fastforce
  with assms(1) have "x |\<notin>| edom E"
    by (simp add: epinsts_def)
  then show ?thesis by (simp add: elookup_None_iff)
qed

lemma sinsts_env_collect: "sinsts_env (qcollect \<Gamma>) = epinsts \<Gamma>"
proof (cases \<Gamma>)
  case (EP m \<rho>)
  show ?thesis
  proof
    show "sinsts_env (qcollect \<Gamma>) \<subseteq> epinsts \<Gamma>"
    proof
      fix E
      assume "E \<in> sinsts_env (qcollect \<Gamma>)"
      then obtain f where f: "\<forall>i. valid_ty (f i)" and E: "E = sinst_env f (qcollect \<Gamma>)"
        unfolding sinsts_env_def by blast
      show "E \<in> epinsts \<Gamma>"
        unfolding epinsts_def
      proof (intro CollectI conjI allI impI)
        show "erow E = eprow \<Gamma>" and "edom E = epdom \<Gamma>"
          using E EP by (simp_all add: sinst_env_collect)
        fix x \<sigma>
        assume "eplookup \<Gamma> x = Some \<sigma>"
        then have "elookup E x = Some (sinst (\<lambda>i. f (prod_encode (x, i))) \<sigma>)"
          using E EP by (simp add: sinst_srename o_def)
        moreover have "sinst (\<lambda>i. f (prod_encode (x, i))) \<sigma> \<in> sinsts \<sigma>"
          using f unfolding sinsts_def by blast
        ultimately show "\<exists>A. elookup E x = Some A \<and> A \<in> sinsts \<sigma>" by blast
      qed
    qed
  next
    show "epinsts \<Gamma> \<subseteq> sinsts_env (qcollect \<Gamma>)"
    proof
      fix E
      assume E: "E \<in> epinsts \<Gamma>"
      have "\<exists>g. fmlookup m x \<noteq> None \<longrightarrow> (\<forall>i. valid_ty (g i)) \<and>
          elookup E x = Some (sinst g (the (fmlookup m x)))" for x
      proof (cases "fmlookup m x")
        case (Some \<sigma>)
        then have "eplookup \<Gamma> x = Some \<sigma>" using EP by simp
        with E obtain A where A: "elookup E x = Some A" "A \<in> sinsts \<sigma>"
          by (rule epinsts_binding)
        then obtain g where "\<forall>i. valid_ty (g i)" "A = sinst g \<sigma>"
          unfolding sinsts_def by blast
        with Some A(1) show ?thesis by auto
      qed simp
      then obtain gs where gs: "\<And>x. fmlookup m x \<noteq> None \<Longrightarrow> (\<forall>i. valid_ty (gs x i)) \<and>
          elookup E x = Some (sinst (gs x) (the (fmlookup m x)))"
        by metis
      define f where "f k = (case prod_decode k of (x, i) \<Rightarrow>
          if fmlookup m x \<noteq> None then gs x i else TVar 0)" for k
      have f_valid: "\<forall>i. valid_ty (f i)"
        using gs by (auto simp: f_def split: prod.split)
      have "sinst_env f (qcollect \<Gamma>) = E"
      proof (rule env_eqI)
        show "erow (sinst_env f (qcollect \<Gamma>)) = erow E"
          using E EP by (simp add: sinst_env_collect epinsts_def)
        fix x
        show "elookup (sinst_env f (qcollect \<Gamma>)) x = elookup E x"
        proof (cases "fmlookup m x")
          case None
          then have "eplookup \<Gamma> x = None"
            using EP by simp
          with E have "elookup E x = None"
            by (rule epinsts_None)
          with None EP show ?thesis by (simp add: sinst_env_collect)
        next
          case (Some \<sigma>)
          have "sinst (\<lambda>i. f (prod_encode (x, i))) \<sigma> = sinst (gs x) \<sigma>"
            using Some by (simp add: f_def)
          with Some gs[of x] EP show ?thesis by (simp add: sinst_srename o_def)
        qed
      qed
      with f_valid show "E \<in> sinsts_env (qcollect \<Gamma>)"
        unfolding sinsts_env_def by blast
    qed
  qed
qed

lemma collect_ext_binds:
  obtains m' \<rho>' where "qcollect \<Gamma> = SE m' \<rho>'" and
    "qcollect (\<lblot>x : \<sigma>\<rblot> \<Gamma>) = SE (fmupd x (srename (\<lambda>i. prod_encode (x, i)) \<sigma>) m') \<rho>'"
proof (cases \<Gamma>)
  case (EP m \<rho>)
  show ?thesis
    by (rule that[of "fmmap_keys (\<lambda>x \<sigma>. srename (\<lambda>i. prod_encode (x, i)) \<sigma>) m" \<rho>])
      (simp_all add: EP fmmap_keys_fmupd')
qed

lemma epinsts_ext:
  assumes x: "x |\<notin>| epdom \<Gamma>"
  shows "E \<in> epinsts (\<lblot>x : \<sigma>\<rblot> \<Gamma>) \<longleftrightarrow>
    (\<exists>A E'. E = \<lbrace>x : A\<rbrace> E' \<and> x |\<notin>| edom E' \<and> A \<in> sinsts \<sigma> \<and> E' \<in> epinsts \<Gamma>)"
proof
  assume E: "E \<in> epinsts (\<lblot>x : \<sigma>\<rblot> \<Gamma>)"
  have lkx: "eplookup (\<lblot>x : \<sigma>\<rblot> \<Gamma>) x = Some \<sigma>"
    by simp
  obtain A where A: "elookup E x = Some A" "A \<in> sinsts \<sigma>"
    using E lkx by (rule epinsts_binding)
  let ?E' = "env_drop x E"
  have eq: "E = \<lbrace>x : A\<rbrace> ?E'" using A(1) by (simp add: env_ext_drop)
  have "?E' \<in> epinsts \<Gamma>"
    unfolding epinsts_def
  proof (intro CollectI conjI allI impI)
    show "erow ?E' = eprow \<Gamma>"
      using E by (simp add: epinsts_def)
    show "edom ?E' = epdom \<Gamma>"
      using E x by (auto simp: epinsts_def)
    fix y \<tau>
    assume y: "eplookup \<Gamma> y = Some \<tau>"
    then have yx: "y \<noteq> x"
      using x eplookup_epdom by fastforce
    with y have "eplookup (\<lblot>x : \<sigma>\<rblot> \<Gamma>) y = Some \<tau>" by simp
    with E obtain A' where "elookup E y = Some A'" "A' \<in> sinsts \<tau>"
      by (rule epinsts_binding)
    with yx show "\<exists>A. elookup ?E' y = Some A \<and> A \<in> sinsts \<tau>" by simp
  qed
  moreover have "x |\<notin>| edom ?E'" by simp
  ultimately show "\<exists>A E'. E = \<lbrace>x : A\<rbrace> E' \<and> x |\<notin>| edom E' \<and> A \<in> sinsts \<sigma> \<and> E' \<in> epinsts \<Gamma>"
    using eq A(2) by blast
next
  assume "\<exists>A E'. E = \<lbrace>x : A\<rbrace> E' \<and> x |\<notin>| edom E' \<and> A \<in> sinsts \<sigma> \<and> E' \<in> epinsts \<Gamma>"
  then obtain A E' where E: "E = \<lbrace>x : A\<rbrace> E'" and xE': "x |\<notin>| edom E'"
    and A: "A \<in> sinsts \<sigma>" and E': "E' \<in> epinsts \<Gamma>"
    by blast
  show "E \<in> epinsts (\<lblot>x : \<sigma>\<rblot> \<Gamma>)"
    unfolding epinsts_def
  proof (intro CollectI conjI allI impI)
    show "erow E = eprow (\<lblot>x : \<sigma>\<rblot> \<Gamma>)" and "edom E = epdom (\<lblot>x : \<sigma>\<rblot> \<Gamma>)"
      using E E' by (simp_all add: epinsts_def)
    fix y \<tau>
    assume y: "eplookup (\<lblot>x : \<sigma>\<rblot> \<Gamma>) y = Some \<tau>"
    show "\<exists>A. elookup E y = Some A \<and> A \<in> sinsts \<tau>"
    proof (cases "y = x")
      case True
      with y E A show ?thesis by simp
    next
      case False
      with y have "eplookup \<Gamma> y = Some \<tau>" by simp
      with E' obtain A' where "elookup E' y = Some A'" "A' \<in> sinsts \<tau>"
        by (rule epinsts_binding)
      with False E show ?thesis by simp
    qed
  qed
qed

lemma sinsts_sopen_subset: "valid_ty B \<Longrightarrow> sinsts (sopen i B \<sigma>) \<subseteq> sinsts \<sigma>"
proof
  fix A
  assume B: "valid_ty B" and "A \<in> sinsts (sopen i B \<sigma>)"
  then obtain f where f: "\<forall>j. valid_ty (f j)" and A: "A = sinst f (sopen i B \<sigma>)"
    unfolding sinsts_def by blast
  have "A = sinst (f(i := B)) \<sigma>" using A by (simp add: sinst_sopen)
  moreover have "\<forall>j. valid_ty ((f(i := B)) j)" using f B by simp
  ultimately show "A \<in> sinsts \<sigma>"
    unfolding sinsts_def by blast
qed

text \<open>The substitution \<open>[\<alpha> := C, \<gamma> := \<alpha>]\<close> of the cases EnvGen and TypeGen of the proof
  (note G25).\<close>

definition swap_subst :: "tvar \<Rightarrow> ty \<Rightarrow> tvar \<Rightarrow> subst" where
  "swap_subst \<alpha> C \<gamma> = (TVar(\<alpha> := C, \<gamma> := TVar \<alpha>), \<lambda>\<rho>. Env fmempty \<rho>)"

lemma valid_swap_subst: "valid_ty C \<Longrightarrow> valid_subst (swap_subst \<alpha> C \<gamma>)"
proof -
  assume C: "valid_ty C"
  have "valid_subst (TVar(\<alpha> := C, \<gamma> := TVar \<alpha>), snd id_subst)"
  proof (rule valid_subst_fst[OF valid_id_subst, where S = "{\<alpha>, \<gamma>}"])
    show "valid_ty ((TVar(\<alpha> := C, \<gamma> := TVar \<alpha>)) \<beta>)" if "\<beta> \<in> {\<alpha>, \<gamma>}" for \<beta>
      using C by simp
    show "finite {\<alpha>, \<gamma>}" by simp
    show "(TVar(\<alpha> := C, \<gamma> := TVar \<alpha>)) \<beta> = fst id_subst \<beta>" if "\<beta> \<notin> {\<alpha>, \<gamma>}" for \<beta>
      using that by (simp add: id_subst_def)
  qed
  then show ?thesis by (simp add: swap_subst_def id_subst_def)
qed

lemma swap_subst_rename:
  assumes "\<gamma> \<noteq> \<alpha>" and "Inl \<gamma> \<notin> ftv T"
  shows "tsubst (swap_subst \<alpha> C \<gamma>) (tsubst (tsingle \<alpha> (TVar \<gamma>)) T) = T"
proof -
  have "tsubst (tsingle \<alpha> (TVar \<gamma>) \<circ>\<^sub>s swap_subst \<alpha> C \<gamma>) T = tsubst id_subst T"
  proof (rule tsubst_cong)
    show "sagree (tsingle \<alpha> (TVar \<gamma>) \<circ>\<^sub>s swap_subst \<alpha> C \<gamma>) id_subst (ftv T)"
      using assms by (auto simp: sagree_def tsingle_def swap_subst_def id_subst_def)
  qed
  then show ?thesis by (simp add: tsubst_scomp)
qed

lemma swap_subst_rename_env:
  assumes "\<gamma> \<noteq> \<alpha>" and "Inl \<gamma> \<notin> ftv_env T"
  shows "esubst (swap_subst \<alpha> C \<gamma>) (esubst (tsingle \<alpha> (TVar \<gamma>)) T) = T"
proof -
  have "esubst (tsingle \<alpha> (TVar \<gamma>) \<circ>\<^sub>s swap_subst \<alpha> C \<gamma>) T = esubst id_subst T"
  proof (rule esubst_cong)
    show "sagree (tsingle \<alpha> (TVar \<gamma>) \<circ>\<^sub>s swap_subst \<alpha> C \<gamma>) id_subst (ftv_env T)"
      using assms by (auto simp: sagree_def tsingle_def swap_subst_def id_subst_def)
  qed
  then show ?thesis by (simp add: esubst_scomp)
qed

lemma swap_subst_idle_env:
  assumes "\<alpha> \<notin> Ftv_env e" and "\<gamma> \<notin> Ftv_env e"
  shows "ssubst_env (swap_subst \<alpha> C \<gamma>) e = e"
proof (rule ssubst_env_idle)
  have "sdom (swap_subst \<alpha> C \<gamma>) \<subseteq> {Inl \<alpha>, Inl \<gamma>}"
    by (auto simp: sdom_def swap_subst_def split: if_splits)
  then show "sdom (swap_subst \<alpha> C \<gamma>) \<inter> sftv_env e = {}"
    using assms by auto
qed

text \<open>An instance of \<open>\<forall>\<alpha>.\<sigma>\<close> is \<open>A'[\<alpha> := C, \<gamma> := \<alpha>]\<close> for an instance \<open>A'\<close> of \<open>\<sigma>\<close> and a fresh
  \<open>\<gamma>\<close>.\<close>

lemma sinsts_sclose_decomp:
  assumes A: "A \<in> sinsts (sclose \<alpha> i \<sigma>)" and i: "i \<notin> sbnd \<sigma>" and X: "finite X"
  obtains \<gamma> C B where "\<gamma> \<notin> X" and "\<gamma> \<noteq> \<alpha>" and "valid_ty C" and "B \<in> sinsts \<sigma>"
    and "tsubst (swap_subst \<alpha> C \<gamma>) B = A"
proof -
  from A obtain f where f: "\<forall>j. valid_ty (f j)" and A_eq: "A = sinst f (sclose \<alpha> i \<sigma>)"
    unfolding sinsts_def by blast
  define Y where "Y = X \<union> {\<alpha>} \<union> Ftv \<sigma> \<union> (\<Union>j \<in> insert i (sbnd \<sigma>). {\<beta>. Inl \<beta> \<in> ftv (f j)})"
  have finY: "finite Y"
  proof -
    have "finite {\<beta>. Inl \<beta> \<in> ftv (f j)}" for j
      using finite_sftv[of "smono (f j)"] by (simp add: finite_Inl_vimage)
    then show ?thesis using X by (simp add: Y_def)
  qed
  define \<gamma> where "\<gamma> = fresh_tvar Y 0"
  have \<gamma>Y: "\<gamma> \<notin> Y" unfolding \<gamma>_def using finY by (rule fresh_tvar_notin)
  let ?C = "f i"
  let ?g = "\<lambda>j. tsubst (tsingle \<alpha> (TVar \<gamma>)) (f j)"
  let ?B = "sinst ?g \<sigma>"
  have B: "?B \<in> sinsts \<sigma>"
    using f unfolding sinsts_def by (auto simp: valid_tsubst valid_tsingle_iff)
  have "tsubst (swap_subst \<alpha> ?C \<gamma>) ?B = sinst (\<lambda>j. tsubst (swap_subst \<alpha> ?C \<gamma>) (?g j)) (ssubst (swap_subst \<alpha> ?C \<gamma>) \<sigma>)"
    by (rule sinst_ssubst[symmetric])
  also have "ssubst (swap_subst \<alpha> ?C \<gamma>) \<sigma> = ssubst (tsingle \<alpha> ?C) \<sigma>"
  proof (rule ssubst_cong)
    show "sagree (swap_subst \<alpha> ?C \<gamma>) (tsingle \<alpha> ?C) (sftv \<sigma>)"
      using \<gamma>Y by (auto simp: sagree_def swap_subst_def tsingle_def Y_def)
  qed
  also have "sinst (\<lambda>j. tsubst (swap_subst \<alpha> ?C \<gamma>) (?g j)) (ssubst (tsingle \<alpha> ?C) \<sigma>) =
      sinst f (ssubst (tsingle \<alpha> ?C) \<sigma>)"
  proof (rule sinst_cong)
    fix j
    assume "j \<in> sbnd (ssubst (tsingle \<alpha> ?C) \<sigma>)"
    then have "j \<in> sbnd \<sigma>" using sbnd_ssubst_subset by blast
    then have "Inl \<gamma> \<notin> ftv (f j)" using \<gamma>Y by (auto simp: Y_def)
    moreover have "\<gamma> \<noteq> \<alpha>" using \<gamma>Y by (auto simp: Y_def)
    ultimately show "tsubst (swap_subst \<alpha> ?C \<gamma>) (?g j) = f j"
      using swap_subst_rename[of \<gamma> \<alpha> "f j" ?C] by simp
  qed
  also have "\<dots> = A"
    using A_eq by (simp add: sinst_sclose)
  finally have "tsubst (swap_subst \<alpha> ?C \<gamma>) ?B = A" .
  moreover have "\<gamma> \<notin> X" and "\<gamma> \<noteq> \<alpha>" using \<gamma>Y by (auto simp: Y_def)
  moreover have "valid_ty ?C" using f by simp
  ultimately show ?thesis using that B by blast
qed

text \<open>A renamed instance of an environment polytype is an instance if the renamed variable is
  not free in it.\<close>

lemma epinsts_rename:
  assumes E: "E \<in> epinsts \<Gamma>" and \<alpha>: "\<alpha> \<notin> Ftv_ep \<Gamma>"
  shows "esubst (tsingle \<alpha> (TVar \<gamma>)) E \<in> epinsts \<Gamma>"
proof -
  obtain n \<sigma> where En: "E = Env n \<sigma>" by (cases E)
  have eq: "esubst (tsingle \<alpha> (TVar \<gamma>)) E = Env (fmmap (tsubst (tsingle \<alpha> (TVar \<gamma>))) n) \<sigma>"
    using En by (simp add: tsingle_def)
  show ?thesis
    unfolding epinsts_def
  proof (intro CollectI conjI allI impI)
    show "erow (esubst (tsingle \<alpha> (TVar \<gamma>)) E) = eprow \<Gamma>"
      and "edom (esubst (tsingle \<alpha> (TVar \<gamma>)) E) = epdom \<Gamma>"
      using E eq En by (simp_all add: epinsts_def)
    fix x \<tau>
    assume x: "eplookup \<Gamma> x = Some \<tau>"
    obtain A where A: "elookup E x = Some A" "A \<in> sinsts \<tau>"
      using E x by (rule epinsts_binding)
    then obtain g where g: "\<forall>j. valid_ty (g j)" and Ag: "A = sinst g \<tau>"
      unfolding sinsts_def by blast
    have "\<alpha> \<notin> Ftv \<tau>"
      using \<alpha> Ftv_ep_lookup[OF x] by blast
    then have "ssubst (tsingle \<alpha> (TVar \<gamma>)) \<tau> = \<tau>"
      by (intro ssubst_idle) (auto simp: sdom_def tsingle_def split: if_splits)
    then have "tsubst (tsingle \<alpha> (TVar \<gamma>)) A = sinst (\<lambda>j. tsubst (tsingle \<alpha> (TVar \<gamma>)) (g j)) \<tau>"
      using Ag sinst_ssubst[of "tsingle \<alpha> (TVar \<gamma>)" g \<tau>] by simp
    moreover have "\<forall>j. valid_ty (tsubst (tsingle \<alpha> (TVar \<gamma>)) (g j))"
      using g by (simp add: valid_tsubst valid_tsingle_iff)
    ultimately have "tsubst (tsingle \<alpha> (TVar \<gamma>)) A \<in> sinsts \<tau>"
      unfolding sinsts_def by blast
    moreover have "elookup (esubst (tsingle \<alpha> (TVar \<gamma>)) E) x = Some (tsubst (tsingle \<alpha> (TVar \<gamma>)) A)"
      using A(1) eq En by simp
    ultimately show "\<exists>A. elookup (esubst (tsingle \<alpha> (TVar \<gamma>)) E) x = Some A \<and> A \<in> sinsts \<tau>"
      by blast
  qed
qed


text \<open>An index of a scheme contributes the free variables of its value to the instance.\<close>

lemma ftv_sinst_bnd: "i \<in> sbnd \<sigma> \<Longrightarrow> ftv (f i) \<subseteq> ftv (sinst f \<sigma>)"
  and ftv_sinst_env_bnd: "i \<in> sbnd_env e \<Longrightarrow> ftv (f i) \<subseteq> ftv_env (sinst_env f e)"
proof (induction \<sigma> and e)
  case (SE m \<rho>)
  from SE.prems obtain s where s: "s \<in> fmran' m" and i: "i \<in> sbnd s" by auto
  then obtain x where x: "fmlookup m x = Some s" by (auto simp: fmlookup_ran'_iff)
  have "ftv (f i) \<subseteq> ftv (sinst f s)" using SE.IH[OF s i] .
  also have "\<dots> \<subseteq> ftv_env (Env (fmmap (sinst f) m) \<rho>)"
  proof (rule ftv_sub_ftv_env)
    have "fmlookup (fmmap (sinst f) m) x = Some (sinst f s)" using x by simp
    then show "sinst f s \<in> fmran' (fmmap (sinst f) m)" by (rule fmran'I)
  qed
  finally show ?case by simp
qed auto

lemma sinst_in_sinsts: "(\<And>i. valid_ty (f i)) \<Longrightarrow> sinst f \<sigma> \<in> sinsts \<sigma>"
  unfolding sinsts_def by blast

lemma snd_qsubst [simp]: "snd (qsubst Q f) = (\<lambda>\<rho>. Env fmempty \<rho>)"
  by (simp add: qsubst_def)

lemma esubst_ext_tonly:
  assumes "snd \<theta> = (\<lambda>\<rho>. Env fmempty \<rho>)"
  shows "esubst \<theta> (\<lbrace>x : A\<rbrace> E) = \<lbrace>x : tsubst \<theta> A\<rbrace> esubst \<theta> E"
  using assms by (cases E) (simp add: fmmap_fmupd)

lemma snd_swap_subst [simp]: "snd (swap_subst \<alpha> C \<gamma>) = (\<lambda>\<rho>. Env fmempty \<rho>)"
  by (simp add: swap_subst_def)

text \<open>An instance of an environment polytype has an instance of the scheme of each binding.\<close>

lemma epinsts_choice:
  assumes "E \<in> epinsts (EP m \<rho>)"
  obtains gs where "E = Env (fmmap_keys (\<lambda>x \<sigma>. sinst (gs x) \<sigma>) m) \<rho>" and "\<forall>x i. valid_ty (gs x i)"
proof -
  have "E \<in> sinsts_env (qcollect (EP m \<rho>))"
    using assms by (simp only: sinsts_env_collect)
  then obtain f where f: "\<forall>i. valid_ty (f i)" and E: "E = sinst_env f (qcollect (EP m \<rho>))"
    unfolding sinsts_env_def by blast
  let ?gs = "\<lambda>x i. f (prod_encode (x, i))"
  have "E = Env (fmmap_keys (\<lambda>x \<sigma>. sinst (?gs x) \<sigma>) m) \<rho>"
    using E by (simp only: sinst_env_collect)
  moreover have "\<forall>x i. valid_ty (?gs x i)" using f by simp
  ultimately show ?thesis by (rule that)
qed

text \<open>Case (3) of the proof (note G25): the instance of \<open>\<Gamma>'\<close> that has distinct fresh type
  variables for the indices of its bindings.  Each fresh variable occurs in one binding only,
  so the closure quantifies it, and the closure is more general than \<open>collect(\<Gamma>')\<close>.\<close>

lemma closure_fresh_inst:
  assumes X: "finite X" and FX: "F \<subseteq> X" and GX: "Ftv_ep \<Gamma>' \<subseteq> X"
  obtains E where "E \<in> epinsts \<Gamma>'" and "closure E F \<preceq>\<^sub>e qcollect \<Gamma>'"
proof (cases \<Gamma>')
  case (EP m \<rho>)
  define h where "h p = fresh_tvar X (prod_encode p)" for p
  have hX: "h p \<notin> X" for p
    unfolding h_def using X by (rule fresh_tvar_notin)
  have h_inj: "inj h"
  proof (rule injI)
    fix p q
    assume "h p = h q"
    then have "fresh_tvar X (prod_encode p) = fresh_tvar X (prod_encode q)"
      by (simp add: h_def)
    then have "prod_encode p = prod_encode q"
      by (rule injD[OF inj_fresh_tvar])
    then show "p = q" by simp
  qed
  let ?E = "Env (fmmap_keys (\<lambda>x \<sigma>. sinst (\<lambda>i. TVar (h (x, i))) \<sigma>) m) \<rho>"
  have E_in: "?E \<in> epinsts \<Gamma>'"
    unfolding epinsts_def
  proof (intro CollectI conjI allI impI)
    show "erow ?E = eprow \<Gamma>'" and "edom ?E = epdom \<Gamma>'" using EP by simp_all
    fix x \<sigma>
    assume "eplookup \<Gamma>' x = Some \<sigma>"
    then have "elookup ?E x = Some (sinst (\<lambda>i. TVar (h (x, i))) \<sigma>)" using EP by simp
    moreover have "sinst (\<lambda>i. TVar (h (x, i))) \<sigma> \<in> sinsts \<sigma>"
      by (rule sinst_in_sinsts) simp
    ultimately show "\<exists>A. elookup ?E x = Some A \<and> A \<in> sinsts \<sigma>" by blast
  qed
  have Ftv_m: "Ftv \<sigma> \<subseteq> X" if "fmlookup m x = Some \<sigma>" for x \<sigma>
  proof -
    have "eplookup \<Gamma>' x = Some \<sigma>" using that EP by simp
    then have "Ftv \<sigma> \<subseteq> Ftv_ep \<Gamma>'" by (rule Ftv_ep_lookup)
    then show ?thesis using GX by blast
  qed
  have inQ: "h (x, i) \<in> clos_vars ?E F" if xm: "fmlookup m x = Some \<sigma>" and i: "i \<in> sbnd \<sigma>"
    for x \<sigma> i
  proof -
    have "\<exists>!y. \<exists>A. elookup ?E y = Some A \<and> Inl (h (x, i)) \<in> ftv A"
    proof (rule ex1I[of _ x])
      have "ftv (TVar (h (x, i))) \<subseteq> ftv (sinst (\<lambda>i. TVar (h (x, i))) \<sigma>)"
        using ftv_sinst_bnd[OF i, of "\<lambda>i. TVar (h (x, i))"] by simp
      then show "\<exists>A. elookup ?E x = Some A \<and> Inl (h (x, i)) \<in> ftv A"
        using xm by auto
    next
      fix y
      assume "\<exists>A. elookup ?E y = Some A \<and> Inl (h (x, i)) \<in> ftv A"
      then obtain \<tau> where y: "fmlookup m y = Some \<tau>"
        and inA: "Inl (h (x, i)) \<in> ftv (sinst (\<lambda>j. TVar (h (y, j))) \<tau>)"
        by auto
      have "Inl (h (x, i)) \<in> sftv \<tau> \<or> (\<exists>j \<in> sbnd \<tau>. Inl (h (x, i)) \<in> ftv (TVar (h (y, j))))"
        using inA ftv_sinst[of "\<lambda>j. TVar (h (y, j))" \<tau>] by blast
      then show "y = x"
      proof
        assume "Inl (h (x, i)) \<in> sftv \<tau>"
        then have "h (x, i) \<in> Ftv \<tau>" by simp
        with Ftv_m[OF y] hX show "y = x" by blast
      next
        assume "\<exists>j \<in> sbnd \<tau>. Inl (h (x, i)) \<in> ftv (TVar (h (y, j)))"
        then obtain j where "h (x, i) = h (y, j)" by auto
        then have "(x, i) = (y, j)" by (rule injD[OF h_inj])
        then show "y = x" by simp
      qed
    qed
    moreover have "h (x, i) \<notin> F" using FX hX by blast
    ultimately show ?thesis unfolding clos_vars_def by blast
  qed
  have "closure ?E F \<preceq>\<^sub>e qcollect \<Gamma>'"
    unfolding gen_inst_env_iff sinsts_env_collect
  proof
    fix E1
    assume "E1 \<in> epinsts \<Gamma>'"
    then have "E1 \<in> epinsts (EP m \<rho>)" using EP by simp
    then obtain gs where E1: "E1 = Env (fmmap_keys (\<lambda>x \<sigma>. sinst (gs x) \<sigma>) m) \<rho>"
      and gs: "\<forall>x i. valid_ty (gs x i)"
      by (rule epinsts_choice)
    define f' where "f' \<beta> = (if \<beta> \<in> range h then case_prod gs (inv h \<beta>) else TVar \<beta>)" for \<beta>
    have f'_h: "f' (h (x, i)) = gs x i" for x i
    proof -
      have "h (x, i) \<in> range h" by (rule rangeI)
      moreover have "inv h (h (x, i)) = (x, i)" using h_inj by (rule inv_f_f)
      ultimately show ?thesis by (simp add: f'_def)
    qed
    have f'_other: "f' \<beta> = TVar \<beta>" if "\<beta> \<in> X" for \<beta>
    proof -
      have "\<beta> \<notin> range h" using that hX by blast
      then show ?thesis by (simp add: f'_def)
    qed
    have f'_valid: "\<forall>\<beta>. valid_ty (f' \<beta>)"
      by (auto simp: f'_def gs split: prod.split)
    let ?q = "qsubst (clos_vars ?E F) f'"
    have bind: "tsubst ?q (sinst (\<lambda>i. TVar (h (x, i))) \<sigma>) = sinst (gs x) \<sigma>"
      if xm: "fmlookup m x = Some \<sigma>" for x \<sigma>
    proof -
      have "tsubst ?q (sinst (\<lambda>i. TVar (h (x, i))) \<sigma>) =
          sinst (\<lambda>i. tsubst ?q (TVar (h (x, i)))) (ssubst ?q \<sigma>)"
        by (rule sinst_ssubst[symmetric])
      also have "ssubst ?q \<sigma> = \<sigma>"
      proof (rule ssubst_idle)
        have "Inl \<beta> \<notin> sdom ?q" if "\<beta> \<in> Ftv \<sigma>" for \<beta>
        proof -
          have "\<beta> \<in> X" using that Ftv_m[OF xm] by blast
          then have "f' \<beta> = TVar \<beta>" by (rule f'_other)
          then show ?thesis by (simp add: in_sdom_iff qsubst_def)
        qed
        moreover have "Inr r \<notin> sdom ?q" for r
          by (simp add: in_sdom_iff)
        ultimately show "sdom ?q \<inter> sftv \<sigma> = {}"
          unfolding sftv_def by blast
      qed
      also have "sinst (\<lambda>i. tsubst ?q (TVar (h (x, i)))) \<sigma> = sinst (gs x) \<sigma>"
      proof (rule sinst_cong)
        fix i
        assume "i \<in> sbnd \<sigma>"
        then have "h (x, i) \<in> clos_vars ?E F" by (rule inQ[OF xm])
        then show "tsubst ?q (TVar (h (x, i))) = gs x i"
          by (simp add: qsubst_def f'_h)
      qed
      finally show ?thesis .
    qed
    have "E1 = esubst ?q ?E"
    proof (rule env_eqI)
      show "erow E1 = erow (esubst ?q ?E)" using E1 by simp
      fix x
      show "elookup E1 x = elookup (esubst ?q ?E) x"
        using E1 bind by (cases "fmlookup m x") simp_all
    qed
    then have "E1 = sinst_env f' (closure ?E F)"
      by (simp only: sinst_env_closure)
    with f'_valid show "E1 \<in> sinsts_env (closure ?E F)"
      unfolding sinsts_env_def by blast
  qed
  with E_in show ?thesis by (rule that)
qed

text \<open>Lemma 6 is proved for every instance \<open>T\<close> of \<open>\<E>\<close> by induction on the derivation, as in
  the revised proof (note G25): in case Comp the fresh instance of \<open>closure_fresh_inst\<close>
  and Lemma 3 are used, and in cases TypeGen and EnvGen Lemma 8 with the substitution
  \<open>[\<alpha> := C, \<gamma> := \<alpha>]\<close>.\<close>

theorem Lemma_6_inst: "\<Gamma> \<turnstile> M : \<E> \<Longrightarrow> T \<in> uinsts \<E> \<Longrightarrow> qcollect \<Gamma> \<triangleright> M : T"
proof (induction arbitrary: T rule: mltyping.induct)
  case (Var x \<Gamma> \<sigma>)
  from Var.prems obtain g where g: "\<forall>i. valid_ty (g i)" and T: "T = sinst g \<sigma>"
    by (auto simp: sinsts_def)
  obtain m' \<rho>' where c: "qcollect \<Gamma> = SE m' \<rho>'"
    and cx: "qcollect (\<lblot>x : \<sigma>\<rblot> \<Gamma>) = SE (fmupd x (srename (\<lambda>i. prod_encode (x, i)) \<sigma>) m') \<rho>'"
    by (rule collect_ext_binds)
  let ?c = "srename (\<lambda>i. prod_encode (x, i)) \<sigma>"
  let ?f = "\<lambda>k. g (snd (prod_decode k))"
  have "valid_senv (qcollect (\<lblot>x : \<sigma>\<rblot> \<Gamma>))" using Var.hyps(2) by simp
  then have v: "valid_senv (SE (fmupd x ?c m') \<rho>')" by (simp only: cx)
  have eq: "sinst ?f ?c = T"
    using T by (simp add: sinst_srename o_def)
  have "SE (fmupd x ?c m') \<rho>' \<triangleright> Var x : sinst ?f ?c"
    using v g by (intro sdtyping.Var) simp_all
  then have "SE (fmupd x ?c m') \<rho>' \<triangleright> Var x : T" by (simp only: eq)
  then show ?case by (simp only: cx)
next
  case (Lam x A \<Gamma> M B \<sigma>)
  obtain m' \<rho>' where cx: "\<And>\<tau>. qcollect (\<lblot>x : \<tau>\<rblot> \<Gamma>) = SE (fmupd x (srename (\<lambda>i. prod_encode (x, i)) \<tau>) m') \<rho>'"
  proof (cases \<Gamma>)
    case (EP m \<rho>)
    show ?thesis
      by (rule that[of "fmmap_keys (\<lambda>x \<sigma>. srename (\<lambda>i. prod_encode (x, i)) \<sigma>) m" \<rho>])
        (simp add: EP fmmap_keys_fmupd')
  qed
  have "qcollect (\<lblot>x : smono A\<rblot> \<Gamma>) \<triangleright> M : B"
    by (rule Lam.IH) simp
  then have "SE (fmupd x (smono A) m') \<rho>' \<triangleright> M : B"
    by (simp add: cx)
  then have "SE (fmupd x (srename (\<lambda>i. prod_encode (x, i)) \<sigma>) m') \<rho>' \<triangleright> Lam x M : A \<rightarrow> B"
    using Lam.hyps(3) by (intro sdtyping.Lam) simp_all
  moreover have "T = A \<rightarrow> B"
    using Lam.prems by (simp only: uinsts_ug sinsts_smono singleton_iff)
  ultimately show ?case by (simp add: cx)
next
  case (App \<Gamma> M A B N)
  have "qcollect \<Gamma> \<triangleright> M : A \<rightarrow> B"
    by (rule App.IH(1)) (simp only: uinsts_ug sinsts_smono singleton_iff)
  moreover have "qcollect \<Gamma> \<triangleright> N : A" by (rule App.IH(2)) simp
  ultimately have "qcollect \<Gamma> \<triangleright> App M N : B" by (rule sdtyping.App)
  moreover have "T = B" using App.prems by simp
  ultimately show ?case by simp
next
  case (Id \<Gamma>)
  from Id.prems obtain E where T: "T = TEnv E" and E: "E \<in> epinsts \<Gamma>" by auto
  from E have "E \<in> sinsts_env (qcollect \<Gamma>)" by (simp add: sinsts_env_collect)
  then obtain f where f: "\<forall>i. valid_ty (f i)" and Ef: "E = sinst_env f (qcollect \<Gamma>)"
    unfolding sinsts_env_def by blast
  have "qcollect \<Gamma> \<triangleright> Id : TEnv (sinst_env f (qcollect \<Gamma>))"
    using Id.hyps f by (intro sdtyping.Id) simp_all
  then show ?case by (simp only: T Ef)
next
  case (Extn \<Gamma> M \<sigma> N x \<tau> \<Gamma>')
  from Extn.prems obtain E where T: "T = TEnv E" and E: "E \<in> epinsts (\<lblot>x : \<sigma>\<rblot> \<Gamma>')" by auto
  from E[unfolded epinsts_ext[OF Extn.hyps(3)]] obtain Ax E' where E_eq: "E = \<lbrace>x : Ax\<rbrace> E'"
    and xE': "x |\<notin>| edom E'" and Ax: "Ax \<in> sinsts \<sigma>" and E': "E' \<in> epinsts \<Gamma>'"
    by blast
  obtain C where C: "C \<in> sinsts \<tau>" using sinsts_nonempty by blast
  have "\<lbrace>x : C\<rbrace> E' \<in> epinsts (\<lblot>x : \<tau>\<rblot> \<Gamma>')"
    unfolding epinsts_ext[OF Extn.hyps(3)] using xE' C E' by blast
  then have N: "qcollect \<Gamma> \<triangleright> N : TEnv (\<lbrace>x : C\<rbrace> E')"
    by (intro Extn.IH(2)) auto
  have M: "qcollect \<Gamma> \<triangleright> M : Ax"
    using Ax by (intro Extn.IH(1)) simp
  from M N xE' have "qcollect \<Gamma> \<triangleright> Extn M x N : TEnv (\<lbrace>x : Ax\<rbrace> E')"
    by (rule sdtyping.Extn)
  then show ?case by (simp only: T E_eq)
next
  case (Comp \<Gamma> N \<Gamma>' M \<E>)
  define X where "X = Ftv_ep \<Gamma> \<union> Ftv_ep \<Gamma>'"
  have finX: "finite X" by (simp add: X_def)
  have FX: "Ftv_env (qcollect \<Gamma>) \<subseteq> X" by (auto simp: X_def)
  have GX: "Ftv_ep \<Gamma>' \<subseteq> X" by (auto simp: X_def)
  obtain E where E: "E \<in> epinsts \<Gamma>'" and le: "closure E (Ftv_env (qcollect \<Gamma>)) \<preceq>\<^sub>e qcollect \<Gamma>'"
    by (rule closure_fresh_inst[OF finX FX GX])
  have N: "qcollect \<Gamma> \<triangleright> N : TEnv E"
    using E by (intro Comp.IH(1)) auto
  have "qcollect \<Gamma>' \<triangleright> M : T"
    using Comp.prems by (rule Comp.IH(2))
  then have "closure E (Ftv_env (qcollect \<Gamma>)) \<triangleright> M : T"
    using le by (rule Lemma_3)
  with N show ?case by (rule sdtyping.Comp)
next
  case (TypeGen \<Gamma> M \<sigma> \<alpha> i)
  have Tin: "T \<in> sinsts (sclose \<alpha> i \<sigma>)" using TypeGen.prems by simp
  obtain \<gamma> C B where \<gamma>: "\<gamma> \<notin> Ftv_ep \<Gamma>" and \<gamma>\<alpha>: "\<gamma> \<noteq> \<alpha>" and C: "valid_ty C"
    and B: "B \<in> sinsts \<sigma>" and TB: "tsubst (swap_subst \<alpha> C \<gamma>) B = T"
    by (rule sinsts_sclose_decomp[OF Tin TypeGen.hyps(3) finite_Ftv_ep[of \<Gamma>]])
  have \<theta>: "valid_subst (swap_subst \<alpha> C \<gamma>)" using C by (rule valid_swap_subst)
  have idle: "ssubst_env (swap_subst \<alpha> C \<gamma>) (qcollect \<Gamma>) = qcollect \<Gamma>"
    using TypeGen.hyps(2) \<gamma> by (intro swap_subst_idle_env) simp_all
  have "qcollect \<Gamma> \<triangleright> M : B"
    using B by (intro TypeGen.IH) simp
  then have "ssubst_env (swap_subst \<alpha> C \<gamma>) (qcollect \<Gamma>) \<triangleright> M : tsubst (swap_subst \<alpha> C \<gamma>) B"
    using \<theta> by (rule Lemma_8)
  then have "qcollect \<Gamma> \<triangleright> M : tsubst (swap_subst \<alpha> C \<gamma>) B" by (simp only: idle)
  then show ?case by (simp only: TB)
next
  case (TypeInst \<Gamma> M \<sigma> B i)
  have "T \<in> sinsts \<sigma>"
    using TypeInst.prems sinsts_sopen_subset[OF TypeInst.hyps(2), of i \<sigma>] by auto
  then show ?case by (intro TypeInst.IH) simp
next
  case (EnvGen \<Gamma> M x \<sigma> \<Gamma>' \<alpha> i)
  from EnvGen.prems obtain E where T: "T = TEnv E" and E: "E \<in> epinsts (\<lblot>x : sclose \<alpha> i \<sigma>\<rblot> \<Gamma>')"
    by auto
  from E[unfolded epinsts_ext[OF EnvGen.hyps(2)]] obtain Ax E' where E_eq: "E = \<lbrace>x : Ax\<rbrace> E'"
    and xE': "x |\<notin>| edom E'" and Ax: "Ax \<in> sinsts (sclose \<alpha> i \<sigma>)" and E': "E' \<in> epinsts \<Gamma>'"
    by blast
  define X where "X = Ftv_ep \<Gamma> \<union> {\<beta>. Inl \<beta> \<in> ftv_env E'}"
  have finX: "finite X"
    using finite_sftv_env[of "smono_env E'"] by (simp add: X_def finite_Inl_vimage)
  obtain \<gamma> C B where \<gamma>: "\<gamma> \<notin> X" and \<gamma>\<alpha>: "\<gamma> \<noteq> \<alpha>" and C: "valid_ty C"
    and B: "B \<in> sinsts \<sigma>" and AB: "tsubst (swap_subst \<alpha> C \<gamma>) B = Ax"
    by (rule sinsts_sclose_decomp[OF Ax EnvGen.hyps(4) finX])
  have \<theta>: "valid_subst (swap_subst \<alpha> C \<gamma>)" using C by (rule valid_swap_subst)
  let ?E'' = "esubst (tsingle \<alpha> (TVar \<gamma>)) E'"
  have \<alpha>\<Gamma>': "\<alpha> \<notin> Ftv_ep \<Gamma>'" using EnvGen.hyps(3) by blast
  have E'': "?E'' \<in> epinsts \<Gamma>'"
    using E' \<alpha>\<Gamma>' by (rule epinsts_rename)
  have xE'': "x |\<notin>| edom ?E''"
    using xE' by (simp add: edom_esubst tsingle_def)
  have idle: "ssubst_env (swap_subst \<alpha> C \<gamma>) (qcollect \<Gamma>) = qcollect \<Gamma>"
    using EnvGen.hyps(3) \<gamma> by (intro swap_subst_idle_env) (simp_all add: X_def)
  have E'_back: "esubst (swap_subst \<alpha> C \<gamma>) ?E'' = E'"
    using \<gamma>\<alpha> \<gamma> by (intro swap_subst_rename_env) (simp_all add: X_def)
  have ty_eq: "tsubst (swap_subst \<alpha> C \<gamma>) (TEnv (\<lbrace>x : B\<rbrace> ?E'')) = TEnv (\<lbrace>x : Ax\<rbrace> E')"
    by (simp only: tsubst.simps esubst_ext_tonly[OF snd_swap_subst] E'_back AB)
  have "\<lbrace>x : B\<rbrace> ?E'' \<in> epinsts (\<lblot>x : \<sigma>\<rblot> \<Gamma>')"
    unfolding epinsts_ext[OF EnvGen.hyps(2)] using xE'' B E'' by blast
  then have "qcollect \<Gamma> \<triangleright> M : TEnv (\<lbrace>x : B\<rbrace> ?E'')"
    by (intro EnvGen.IH) auto
  then have "ssubst_env (swap_subst \<alpha> C \<gamma>) (qcollect \<Gamma>) \<triangleright> M :
      tsubst (swap_subst \<alpha> C \<gamma>) (TEnv (\<lbrace>x : B\<rbrace> ?E''))"
    using \<theta> by (rule Lemma_8)
  then have "qcollect \<Gamma> \<triangleright> M : TEnv (\<lbrace>x : Ax\<rbrace> E')" by (simp only: idle ty_eq)
  then show ?case by (simp only: T E_eq)
next
  case (EnvInst \<Gamma> M x \<sigma> \<Gamma>' B i)
  from EnvInst.prems obtain E where T: "T = TEnv E" and E: "E \<in> epinsts (\<lblot>x : sopen i B \<sigma>\<rblot> \<Gamma>')"
    by auto
  from E[unfolded epinsts_ext[OF EnvInst.hyps(2)]] obtain Ax E' where E_eq: "E = \<lbrace>x : Ax\<rbrace> E'"
    and xE': "x |\<notin>| edom E'" and Ax: "Ax \<in> sinsts (sopen i B \<sigma>)" and E': "E' \<in> epinsts \<Gamma>'"
    by blast
  have "Ax \<in> sinsts \<sigma>"
    using Ax sinsts_sopen_subset[OF EnvInst.hyps(3), of i \<sigma>] by blast
  then have "E \<in> epinsts (\<lblot>x : \<sigma>\<rblot> \<Gamma>')"
    unfolding epinsts_ext[OF EnvInst.hyps(2)] using E_eq xE' E' by blast
  then have "qcollect \<Gamma> \<triangleright> M : TEnv E"
    by (intro EnvInst.IH) auto
  then show ?case by (simp only: T)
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
