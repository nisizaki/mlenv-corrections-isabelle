theory Subject_Reduction
  imports Syntax_Directed Untyped
begin

section \<open>The subject reduction theorems (Section 4.2) and the reductions of Section 3.3\<close>

text \<open>
  Lemma 7 and Theorem 2 of \<^verbatim>\<open>md/4-2-revised.md\<close> (notes G26 and G27), and the two claims
  about reductions in \<^verbatim>\<open>md/3-3-revised.md\<close>: a reduction by rule VarRef, and a term that is
  not typable but reduces to a typable term, so that subject expansion fails.

  Lemma 7 is proved by induction on the reduction for every outermost-quantified environment
  type \<open>\<epsilon>\<close> whose bindings have disjoint sets of indices (\<open>separated\<close>).  The contexts
  \<open>collect(\<Gamma>)\<close> of the lemma, the closures, and the contexts of the premises of rule Lam are
  separated, so the induction hypothesis applies in the contextual cases (note G26).  The
  cases of the rules are proved in \<open>\<triangleright>\<close> itself, with Lemma 3, Lemma 8 and the renaming of the
  type variables quantified by a closure to fresh ones (\<open>closure_ren_le\<close>), instead of the
  detour through \<open>\<turnstile>\<close> of the paper.  Rule Beta2 uses an instance of \<open>\<epsilon>\<close> with fresh type
  variables, each of which occurs in one binding only; this is where the separation of
  \<open>\<epsilon>\<close> is used.  The separation cannot be dropped: for some type whose bindings share an
  index, the lemma fails (\<open>Lemma_7_sep_hyp_needed\<close>).

  The last section formalizes the counterexample of note G21: with the printed closure in
  rule Comp, Lemma 4 fails.
\<close>

subsection \<open>Inversion of the syntax-directed rules\<close>

inductive_cases sdtyping_VarE: "\<epsilon> \<triangleright> Var x : A"
inductive_cases sdtyping_SE_VarE: "SE m \<rho> \<triangleright> Var x : A"
inductive_cases sdtyping_LamE: "\<epsilon> \<triangleright> Lam x M : A"
inductive_cases sdtyping_AppE: "\<epsilon> \<triangleright> App M N : A"
inductive_cases sdtyping_IdE: "\<epsilon> \<triangleright> Id : A"
inductive_cases sdtyping_CompE: "\<epsilon> \<triangleright> Comp M N : A"
inductive_cases sdtyping_ExtnE: "\<epsilon> \<triangleright> Extn M x N : A"

lemma sdtyping_Var_inst:
  assumes "SE m \<rho> \<triangleright> Var x : T" and "fmlookup m x = Some \<sigma>"
  obtains f where "\<forall>i. valid_ty (f i)" and "T = sinst f \<sigma>"
proof -
  from assms(1) obtain \<sigma>' f where T: "T = sinst f \<sigma>'" and lk: "fmlookup m x = Some \<sigma>'"
    and f: "\<forall>i. valid_ty (f i)"
    by (auto elim: sdtyping_SE_VarE)
  from lk assms(2) have "\<sigma>' = \<sigma>" by simp
  with T have "T = sinst f \<sigma>" by simp
  with f show ?thesis by (rule that)
qed

subsection \<open>Facts about the closure\<close>

lemma closure_SE:
  "closure H F = SE (fmmap (\<lambda>T. sclose_map (clos_map H F) (smono T)) (ebinds H)) (erow H)"
  by (cases H) (simp add: closure_def fmap.map_comp o_def)

lemma sinst_closure_bind:
  "sinst f (sclose_map (clos_map H F) (smono T)) = tsubst (qsubst (clos_vars H F) f) T"
  by (simp add: sinst_sclose_map_ssubst map_subst_clos_map)

lemma fmlookup_closure:
  assumes "closure H F = SE m \<rho>"
  shows "fmlookup m x = map_option (\<lambda>T. sclose_map (clos_map H F) (smono T)) (elookup H x)"
proof -
  have "m = fmmap (\<lambda>T. sclose_map (clos_map H F) (smono T)) (ebinds H)"
    using assms closure_SE[of H F] by simp
  then show ?thesis by simp
qed

lemma qsubst_TVar [simp]: "qsubst Q TVar = id_subst"
  by (simp add: qsubst_def id_subst_def fun_eq_iff)

lemma qsubst_idle_env:
  assumes "Q \<inter> Ftv_env e = {}"
  shows "ssubst_env (qsubst Q f) e = e"
proof (rule ssubst_env_idle)
  have "sdom (qsubst Q f) \<subseteq> Inl ` Q"
    by (auto simp: sdom_def qsubst_def split: if_splits)
  then show "sdom (qsubst Q f) \<inter> sftv_env e = {}"
    using assms by (auto simp: sftv_env_def)
qed

lemma closure_idle: "ssubst_env (qsubst (clos_vars H (Ftv_env e)) f) e = e"
  by (rule qsubst_idle_env) (auto simp: clos_vars_def)

lemma ssubst_env_ren_idle:
  assumes "\<forall>\<beta>. \<beta> \<notin> Q \<longrightarrow> fst \<theta> \<beta> = TVar \<beta>" and "snd \<theta> = (\<lambda>\<rho>. Env fmempty \<rho>)"
    and "Q \<inter> Ftv_env e = {}"
  shows "ssubst_env \<theta> e = e"
proof (rule ssubst_env_idle)
  show "sdom \<theta> \<inter> sftv_env e = {}"
    using assms by (auto simp: sdom_def sftv_env_def)
qed

lemma elookup_esubst_tonly:
  "snd \<theta> = (\<lambda>\<rho>. Env fmempty \<rho>) \<Longrightarrow> elookup (esubst \<theta> E) y = map_option (tsubst \<theta>) (elookup E y)"
  by (cases E) simp

text \<open>A binding of \<open>H\<close> can be used with the type it has in \<open>H\<close> under the closure of \<open>H\<close>.\<close>

lemma Var_closure:
  assumes H: "valid_env H" and y: "elookup H y = Some A"
  shows "closure H F \<triangleright> Var y : A"
proof -
  obtain m \<rho> where c: "closure H F = SE m \<rho>" by (cases "closure H F")
  have lk: "fmlookup m y = Some (sclose_map (clos_map H F) (smono A))"
    using fmlookup_closure[OF c, of y] y by simp
  have "valid_senv (closure H F)" using H by simp
  then have v: "valid_senv (SE m \<rho>)" by (simp only: c)
  have eq: "sinst TVar (sclose_map (clos_map H F) (smono A)) = A"
    by (simp add: sinst_closure_bind)
  have "SE m \<rho> \<triangleright> Var y : sinst TVar (sclose_map (clos_map H F) (smono A))"
    using lk v by (intro sdtyping.Var) simp_all
  then have "SE m \<rho> \<triangleright> Var y : A" by (simp only: eq)
  then show ?thesis by (simp only: c)
qed

lemma closure_Var_inv:
  assumes "closure H F \<triangleright> Var y : T"
  obtains f Ty where "\<forall>i. valid_ty (f i)" and "elookup H y = Some Ty"
    and "T = tsubst (qsubst (clos_vars H F) f) Ty"
proof -
  from assms obtain m \<sigma> \<rho> f where c: "closure H F = SE m \<rho>" and T: "T = sinst f \<sigma>"
    and lk: "fmlookup m y = Some \<sigma>" and f: "\<forall>i. valid_ty (f i)"
    by (auto elim: sdtyping_VarE)
  from lk fmlookup_closure[OF c, of y] obtain Ty where Ty: "elookup H y = Some Ty"
    and \<sigma>: "\<sigma> = sclose_map (clos_map H F) (smono Ty)"
    by auto
  have "T = tsubst (qsubst (clos_vars H F) f) Ty"
    using T \<sigma> by (simp add: sinst_closure_bind)
  with f Ty show ?thesis by (rule that)
qed

text \<open>An instance of \<open>\<epsilon>\<close> is \<open>\<epsilon>\<close> itself in the closure of the instance: \<open>\<epsilon>\<close> is at least as
  general (case IdR).\<close>

lemma closure_Id_le:
  assumes f: "\<forall>i. valid_ty (f i)"
  shows "\<epsilon> \<preceq>\<^sub>e closure (sinst_env f \<epsilon>) (Ftv_env \<epsilon>)"
  unfolding gen_inst_env_iff
proof
  fix E
  assume "E \<in> sinsts_env (closure (sinst_env f \<epsilon>) (Ftv_env \<epsilon>))"
  then obtain g where g: "\<forall>i. valid_ty (g i)"
    and E: "E = esubst (qsubst (clos_vars (sinst_env f \<epsilon>) (Ftv_env \<epsilon>)) g) (sinst_env f \<epsilon>)"
    unfolding sinsts_env_closure by blast
  let ?\<theta> = "qsubst (clos_vars (sinst_env f \<epsilon>) (Ftv_env \<epsilon>)) g"
  have \<theta>: "valid_subst ?\<theta>" using g by (intro valid_qsubst) simp_all
  have idle: "ssubst_env ?\<theta> \<epsilon> = \<epsilon>" by (rule closure_idle)
  have "esubst ?\<theta> (sinst_env f \<epsilon>) = sinst_env (\<lambda>i. tsubst ?\<theta> (f i)) \<epsilon>"
    using sinst_env_ssubst[of ?\<theta> f \<epsilon>] by (simp only: idle)
  then have "E = sinst_env (\<lambda>i. tsubst ?\<theta> (f i)) \<epsilon>" using E by simp
  moreover have "\<forall>i. valid_ty (tsubst ?\<theta> (f i))" using f \<theta> by (simp add: valid_tsubst)
  ultimately show "E \<in> sinsts_env \<epsilon>" unfolding sinsts_env_def by blast
qed

text \<open>The renaming lemma \<open>closure_ren_le\<close> for the identity substitution: the type variables
  quantified by the closure are renamed to fresh ones, and the new closure may avoid another
  finite set \<open>F'\<close>.\<close>

lemma closure_rename:
  assumes H: "valid_env H" and F': "finite F'"
  obtains \<theta> where "valid_subst \<theta>" and "\<forall>\<beta>. \<beta> \<notin> clos_vars H F \<longrightarrow> fst \<theta> \<beta> = TVar \<beta>"
    and "snd \<theta> = (\<lambda>\<rho>. Env fmempty \<rho>)" and "closure (esubst \<theta> H) F' \<preceq>\<^sub>e closure H F"
proof -
  obtain \<theta> where v: "valid_subst \<theta>" and ag: "\<forall>\<beta>. \<beta> \<notin> clos_vars H F \<longrightarrow> fst \<theta> \<beta> = fst id_subst \<beta>"
    and sn: "snd \<theta> = snd id_subst" and le: "closure (esubst \<theta> H) F' \<preceq>\<^sub>e ssubst_env id_subst (closure H F)"
    by (rule closure_ren_le[OF valid_id_subst H F'])
  have ag': "\<forall>\<beta>. \<beta> \<notin> clos_vars H F \<longrightarrow> fst \<theta> \<beta> = TVar \<beta>" using ag by (simp add: id_subst_def)
  have sn': "snd \<theta> = (\<lambda>\<rho>. Env fmempty \<rho>)" using sn by (simp add: id_subst_def)
  have le': "closure (esubst \<theta> H) F' \<preceq>\<^sub>e closure H F" using le by simp
  show ?thesis by (rule that[OF v ag' sn' le'])
qed

text \<open>Case Beta1: the scheme of rule Lam for \<open>M\<close>, with \<open>{x : A}\<close> in place of the binding of
  \<open>x\<close> in a closure, is less general than the closure of \<open>{x : A}H'\<close>, if the type variables of
  \<open>A\<close> are avoided by the closure.\<close>

lemma closure_Lam_le:
  assumes c: "closure H F = SE (fmupd x c m) \<rho>" and AF: "{\<alpha>. Inl \<alpha> \<in> ftv A} \<subseteq> F"
  shows "closure (\<lbrace>x : A\<rbrace> env_drop x H) F \<preceq>\<^sub>e SE (fmupd x (smono A) m) \<rho>"
proof -
  let ?H' = "env_drop x H"
  let ?Q = "clos_vars H F"
  let ?HA = "\<lbrace>x : A\<rbrace> ?H'"
  let ?Q2 = "clos_vars ?HA F"
  have lk: "fmlookup (fmupd x c m) y = map_option (\<lambda>T. sclose_map (clos_map H F) (smono T)) (elookup H y)"
    for y
    using c by (rule fmlookup_closure)
  have row: "\<rho> = erow H" using c closure_SE[of H F] by simp
  have Q_Q2: "\<beta> \<in> ?Q2" if \<beta>Q: "\<beta> \<in> ?Q" and yx: "y \<noteq> x" and yH: "elookup H y = Some T"
    and \<beta>T: "Inl \<beta> \<in> ftv T" for \<beta> y T
  proof -
    from \<beta>Q have \<beta>F: "\<beta> \<notin> F" and ex1: "\<exists>!z. \<exists>B. elookup H z = Some B \<and> Inl \<beta> \<in> ftv B"
      by (simp_all add: clos_vars_def)
    from ex1 obtain z where uniq: "\<And>w. (\<exists>B. elookup H w = Some B \<and> Inl \<beta> \<in> ftv B) \<Longrightarrow> w = z"
      by (elim ex1E) blast
    have yz: "y = z" by (rule uniq) (use yH \<beta>T in blast)
    have "\<exists>!w. \<exists>B. elookup ?HA w = Some B \<and> Inl \<beta> \<in> ftv B"
    proof (rule ex1I[of _ y])
      show "\<exists>B. elookup ?HA y = Some B \<and> Inl \<beta> \<in> ftv B" using yx yH \<beta>T by auto
    next
      fix w
      assume "\<exists>B. elookup ?HA w = Some B \<and> Inl \<beta> \<in> ftv B"
      then obtain B where w: "elookup ?HA w = Some B" and \<beta>B: "Inl \<beta> \<in> ftv B" by blast
      show "w = y"
      proof (cases "w = x")
        case True
        with w have "B = A" by simp
        with \<beta>B AF \<beta>F show ?thesis by blast
      next
        case False
        with w have wH: "elookup H w = Some B" by simp
        have "w = z" by (rule uniq) (use wH \<beta>B in blast)
        with yz show ?thesis by simp
      qed
    qed
    then show ?thesis using \<beta>F unfolding clos_vars_def by blast
  qed
  show ?thesis
    unfolding gen_inst_env_iff
  proof
    fix E
    assume "E \<in> sinsts_env (SE (fmupd x (smono A) m) \<rho>)"
    then obtain f where f: "\<forall>i. valid_ty (f i)" and E: "E = sinst_env f (SE (fmupd x (smono A) m) \<rho>)"
      unfolding sinsts_env_def by blast
    define f2 where "f2 \<beta> = (if \<beta> \<in> ?Q then f \<beta> else TVar \<beta>)" for \<beta>
    let ?q = "qsubst ?Q2 f2"
    have qA: "tsubst ?q A = A"
    proof -
      have "sagree ?q id_subst (ftv A)"
        unfolding sagree_def
      proof (intro conjI allI impI)
        fix \<alpha>
        assume "Inl \<alpha> \<in> ftv A"
        then have "\<alpha> \<in> F" using AF by blast
        then have "\<alpha> \<notin> ?Q" by (simp add: clos_vars_def)
        then show "fst ?q \<alpha> = fst id_subst \<alpha>" by (simp add: qsubst_def f2_def id_subst_def)
      next
        fix r
        assume "Inr r \<in> ftv A"
        show "snd ?q r = snd id_subst r" by (simp add: id_subst_def)
      qed
      then show ?thesis using tsubst_cong[of ?q id_subst A] by simp
    qed
    have qT: "tsubst ?q T = tsubst (qsubst ?Q f) T" if yx: "y \<noteq> x" and yH: "elookup H y = Some T"
      for y T
    proof (rule tsubst_cong)
      show "sagree ?q (qsubst ?Q f) (ftv T)"
        unfolding sagree_def
      proof (intro conjI allI impI)
        fix \<beta>
        assume \<beta>T: "Inl \<beta> \<in> ftv T"
        show "fst ?q \<beta> = fst (qsubst ?Q f) \<beta>"
        proof (cases "\<beta> \<in> ?Q")
          case True
          then have "\<beta> \<in> ?Q2" using Q_Q2 yx yH \<beta>T by blast
          with True show ?thesis by (simp add: qsubst_def f2_def)
        next
          case False
          then show ?thesis by (simp add: qsubst_def f2_def)
        qed
      next
        fix r
        assume "Inr r \<in> ftv T"
        show "snd ?q r = snd (qsubst ?Q f) r" by simp
      qed
    qed
    have "E = esubst ?q ?HA"
    proof (rule env_eqI)
      show "erow E = erow (esubst ?q ?HA)" using E row by simp
      fix y
      show "elookup E y = elookup (esubst ?q ?HA) y"
      proof (cases "y = x")
        case True
        then show ?thesis using E qA by (simp add: elookup_esubst_tonly)
      next
        case False
        then have "fmlookup m y = map_option (\<lambda>T. sclose_map (clos_map H F) (smono T)) (elookup H y)"
          using lk[of y] by simp
        then show ?thesis
          using E False qT by (cases "elookup H y") (simp_all add: elookup_esubst_tonly sinst_closure_bind)
      qed
    qed
    then have "E = sinst_env f2 (closure ?HA F)" by (simp only: sinst_env_closure)
    moreover have "\<forall>i. valid_ty (f2 i)" using f by (simp add: f2_def)
    ultimately show "E \<in> sinsts_env (closure ?HA F)" unfolding sinsts_env_def by blast
  qed
qed

subsection \<open>Separated outermost-quantified environment types\<close>

text \<open>Formalization only.  In a separated type the bindings have disjoint sets of indices, so
  that the instances of the bindings can be chosen independently.\<close>

primrec separated :: "senv \<Rightarrow> bool" where
  "separated (SE m \<rho>) \<longleftrightarrow>
     (\<forall>x y \<sigma> \<tau>. fmlookup m x = Some \<sigma> \<longrightarrow> fmlookup m y = Some \<tau> \<longrightarrow> x \<noteq> y \<longrightarrow> sbnd \<sigma> \<inter> sbnd \<tau> = {})"

lemma separated_collect: "separated (qcollect \<Gamma>)"
proof (cases \<Gamma>)
  case (EP m \<rho>)
  show ?thesis
    unfolding EP qcollect.simps separated.simps
  proof (intro allI impI)
    fix x y \<sigma> \<tau>
    assume x: "fmlookup (fmmap_keys (\<lambda>x \<sigma>. srename (\<lambda>i. prod_encode (x, i)) \<sigma>) m) x = Some \<sigma>"
      and y: "fmlookup (fmmap_keys (\<lambda>x \<sigma>. srename (\<lambda>i. prod_encode (x, i)) \<sigma>) m) y = Some \<tau>"
      and xy: "x \<noteq> y"
    from x obtain \<sigma>0 where \<sigma>: "\<sigma> = srename (\<lambda>i. prod_encode (x, i)) \<sigma>0" by auto
    from y obtain \<tau>0 where \<tau>: "\<tau> = srename (\<lambda>i. prod_encode (y, i)) \<tau>0" by auto
    show "sbnd \<sigma> \<inter> sbnd \<tau> = {}"
      using xy by (auto simp: \<sigma> \<tau>)
  qed
qed

lemma separated_closure: "separated (closure H F)"
proof -
  have sb: "sbnd (sclose_map (clos_map H F) (smono T)) = {\<beta>. \<beta> \<in> clos_vars H F \<and> Inl \<beta> \<in> ftv T}" for T
    by (auto simp: sbnd_sclose_map clos_map_def Ftv_smono split: if_splits)
  have disj: "sbnd (sclose_map (clos_map H F) (smono Tx)) \<inter> sbnd (sclose_map (clos_map H F) (smono Ty)) = {}"
    if x: "elookup H x = Some Tx" and y: "elookup H y = Some Ty" and xy: "x \<noteq> y" for x y Tx Ty
  proof -
    have False if \<beta>: "\<beta> \<in> clos_vars H F" and \<beta>x: "Inl \<beta> \<in> ftv Tx" and \<beta>y: "Inl \<beta> \<in> ftv Ty" for \<beta>
    proof -
      from \<beta> have "\<exists>!z. \<exists>B. elookup H z = Some B \<and> Inl \<beta> \<in> ftv B" by (simp add: clos_vars_def)
      then obtain z where uniq: "\<And>w. (\<exists>B. elookup H w = Some B \<and> Inl \<beta> \<in> ftv B) \<Longrightarrow> w = z"
        by (elim ex1E) blast
      have "x = z" by (rule uniq) (use x \<beta>x in blast)
      moreover have "y = z" by (rule uniq) (use y \<beta>y in blast)
      ultimately show False using xy by simp
    qed
    then show ?thesis by (auto simp: sb)
  qed
  show ?thesis
    unfolding closure_SE separated.simps
  proof (intro allI impI)
    fix x y \<sigma> \<tau>
    assume "fmlookup (fmmap (\<lambda>T. sclose_map (clos_map H F) (smono T)) (ebinds H)) x = Some \<sigma>"
      and "fmlookup (fmmap (\<lambda>T. sclose_map (clos_map H F) (smono T)) (ebinds H)) y = Some \<tau>"
      and xy: "x \<noteq> y"
    then obtain Tx Ty where "elookup H x = Some Tx" "\<sigma> = sclose_map (clos_map H F) (smono Tx)"
      and "elookup H y = Some Ty" "\<tau> = sclose_map (clos_map H F) (smono Ty)"
      by auto
    with disj xy show "sbnd \<sigma> \<inter> sbnd \<tau> = {}" by blast
  qed
qed

lemma separated_Lam:
  assumes sep: "separated (SE (fmupd x c m) \<rho>)"
  shows "separated (SE (fmupd x (smono A) m) \<rho>)"
  unfolding separated.simps
proof (intro allI impI)
  fix y z \<sigma> \<tau>
  assume y: "fmlookup (fmupd x (smono A) m) y = Some \<sigma>"
    and z: "fmlookup (fmupd x (smono A) m) z = Some \<tau>" and yz: "y \<noteq> z"
  show "sbnd \<sigma> \<inter> sbnd \<tau> = {}"
  proof (cases "y = x \<or> z = x")
    case True
    with y z show ?thesis by auto
  next
    case False
    with y z have "fmlookup (fmupd x c m) y = Some \<sigma>" "fmlookup (fmupd x c m) z = Some \<tau>"
      by simp_all
    with sep yz show ?thesis by (simp only: separated.simps) blast
  qed
qed

text \<open>The instances of a separated type are those of its distribution; in general an
  instance of \<open>\<epsilon>\<close> is an instance of \<open>dist(\<epsilon>)\<close>.\<close>

lemma sinsts_env_sub_epinsts_dist: "sinsts_env \<epsilon> \<subseteq> epinsts (dist \<epsilon>)"
proof
  fix E
  assume "E \<in> sinsts_env \<epsilon>"
  then obtain f where f: "\<forall>i. valid_ty (f i)" and E: "E = sinst_env f \<epsilon>"
    unfolding sinsts_env_def by blast
  obtain m \<rho> where \<epsilon>: "\<epsilon> = SE m \<rho>" by (cases \<epsilon>)
  show "E \<in> epinsts (dist \<epsilon>)"
    unfolding epinsts_def
  proof (intro CollectI conjI allI impI)
    show "erow E = eprow (dist \<epsilon>)" and "edom E = epdom (dist \<epsilon>)"
      using E \<epsilon> by simp_all
    fix x \<sigma>
    assume "eplookup (dist \<epsilon>) x = Some \<sigma>"
    then have "elookup E x = Some (sinst f \<sigma>)" using E \<epsilon> by simp
    moreover have "sinst f \<sigma> \<in> sinsts \<sigma>" using f by (intro sinst_in_sinsts) simp
    ultimately show "\<exists>A. elookup E x = Some A \<and> A \<in> sinsts \<sigma>" by blast
  qed
qed

lemma epinsts_dist_sub_sinsts_env:
  assumes sep: "separated \<epsilon>"
  shows "epinsts (dist \<epsilon>) \<subseteq> sinsts_env \<epsilon>"
proof
  fix E
  assume E: "E \<in> epinsts (dist \<epsilon>)"
  obtain m \<rho> where \<epsilon>: "\<epsilon> = SE m \<rho>" by (cases \<epsilon>)
  from E \<epsilon> have "E \<in> epinsts (EP m \<rho>)" by simp
  then obtain gs where E_eq: "E = Env (fmmap_keys (\<lambda>x \<sigma>. sinst (gs x) \<sigma>) m) \<rho>"
    and gs: "\<forall>x i. valid_ty (gs x i)"
    by (rule epinsts_choice)
  have sep_m: "\<forall>x y \<sigma> \<tau>. fmlookup m x = Some \<sigma> \<longrightarrow> fmlookup m y = Some \<tau> \<longrightarrow> x \<noteq> y \<longrightarrow>
      sbnd \<sigma> \<inter> sbnd \<tau> = {}"
    using sep \<epsilon> by simp
  have sep': "x = y" if xm: "fmlookup m x = Some \<sigma>" and ym: "fmlookup m y = Some \<tau>"
    and i\<sigma>: "i \<in> sbnd \<sigma>" and i\<tau>: "i \<in> sbnd \<tau>" for x y \<sigma> \<tau> i
  proof (rule ccontr)
    assume "x \<noteq> y"
    with sep_m xm ym have "sbnd \<sigma> \<inter> sbnd \<tau> = {}" by blast
    with i\<sigma> i\<tau> show False by blast
  qed
  define f where "f i = (if \<exists>x \<sigma>. fmlookup m x = Some \<sigma> \<and> i \<in> sbnd \<sigma>
      then gs (SOME x. \<exists>\<sigma>. fmlookup m x = Some \<sigma> \<and> i \<in> sbnd \<sigma>) i else TVar 0)" for i
  have f_x: "f i = gs x i" if xm: "fmlookup m x = Some \<sigma>" and i: "i \<in> sbnd \<sigma>" for x \<sigma> i
  proof -
    have ex: "\<exists>x \<sigma>. fmlookup m x = Some \<sigma> \<and> i \<in> sbnd \<sigma>" using xm i by blast
    let ?x = "SOME x. \<exists>\<sigma>. fmlookup m x = Some \<sigma> \<and> i \<in> sbnd \<sigma>"
    have "\<exists>\<sigma>. fmlookup m ?x = Some \<sigma> \<and> i \<in> sbnd \<sigma>"
      using ex by (rule someI_ex)
    then obtain \<sigma>' where "fmlookup m ?x = Some \<sigma>'" "i \<in> sbnd \<sigma>'" by blast
    then have "?x = x" using xm i sep' by blast
    then show ?thesis using ex by (simp add: f_def)
  qed
  have "sinst_env f \<epsilon> = E"
  proof -
    have "fmmap (sinst f) m = fmmap_keys (\<lambda>x \<sigma>. sinst (gs x) \<sigma>) m"
    proof (rule fmap_ext)
      fix x
      show "fmlookup (fmmap (sinst f) m) x = fmlookup (fmmap_keys (\<lambda>x \<sigma>. sinst (gs x) \<sigma>) m) x"
      proof (cases "fmlookup m x")
        case (Some \<sigma>)
        have "sinst f \<sigma> = sinst (gs x) \<sigma>"
          by (rule sinst_cong) (rule f_x[OF Some])
        with Some show ?thesis by simp
      qed simp
    qed
    then show ?thesis using E_eq \<epsilon> by simp
  qed
  moreover have "\<forall>i. valid_ty (f i)" using gs by (simp add: f_def)
  ultimately show "E \<in> sinsts_env \<epsilon>"
    unfolding sinsts_env_def by blast
qed

lemma separated_insts_eq:
  assumes "separated \<epsilon>"
  shows "sinsts_env \<epsilon> = sinsts_env (qcollect (dist \<epsilon>))"
  using sinsts_env_sub_epinsts_dist[of \<epsilon>] epinsts_dist_sub_sinsts_env[OF assms]
  by (auto simp: sinsts_env_collect)

text \<open>Case Beta2: a separated type has an instance with fresh type variables whose closure is
  at least as general as the type.\<close>

lemma separated_fresh_inst:
  assumes sep: "separated \<epsilon>" and X: "finite X" and FX: "F \<subseteq> X" and EX: "Ftv_env \<epsilon> \<subseteq> X"
  obtains f where "\<forall>i. valid_ty (f i)" and "closure (sinst_env f \<epsilon>) F \<preceq>\<^sub>e \<epsilon>"
proof -
  have GX: "Ftv_ep (dist \<epsilon>) \<subseteq> X" using EX by simp
  obtain E where E: "E \<in> epinsts (dist \<epsilon>)" and le: "closure E F \<preceq>\<^sub>e qcollect (dist \<epsilon>)"
    by (rule closure_fresh_inst[OF X FX GX])
  from E have "E \<in> sinsts_env \<epsilon>" using epinsts_dist_sub_sinsts_env[OF sep] by blast
  then obtain f where f: "\<forall>i. valid_ty (f i)" and Ef: "E = sinst_env f \<epsilon>"
    unfolding sinsts_env_def by blast
  have "qcollect (dist \<epsilon>) \<preceq>\<^sub>e \<epsilon>"
    using separated_insts_eq[OF sep] by (simp add: gen_inst_env_iff)
  with le have "closure E F \<preceq>\<^sub>e \<epsilon>"
    by (auto simp: gen_inst_env_iff)
  then have "closure (sinst_env f \<epsilon>) F \<preceq>\<^sub>e \<epsilon>" by (simp only: Ef)
  with f show ?thesis by (rule that)
qed

subsection \<open>The cases of the substitution rules and the beta rules\<close>

lemma assoc_step:
  assumes N: "\<epsilon> \<triangleright> N : TEnv H1" and M: "closure H1 (Ftv_env \<epsilon>) \<triangleright> M : TEnv H2"
    and L: "closure H2 (Ftv_env (closure H1 (Ftv_env \<epsilon>))) \<triangleright> L : A"
  shows "\<epsilon> \<triangleright> Comp L (Comp M N) : A"
proof -
  let ?\<epsilon>1 = "closure H1 (Ftv_env \<epsilon>)"
  have H2: "valid_env H2" using sdtyping_valid[OF M] by simp
  obtain \<theta> where \<theta>: "valid_subst \<theta>"
    and ag: "\<forall>\<beta>. \<beta> \<notin> clos_vars H2 (Ftv_env ?\<epsilon>1) \<longrightarrow> fst \<theta> \<beta> = TVar \<beta>"
    and sn: "snd \<theta> = (\<lambda>\<rho>. Env fmempty \<rho>)"
    and le: "closure (esubst \<theta> H2) (Ftv_env \<epsilon>) \<preceq>\<^sub>e closure H2 (Ftv_env ?\<epsilon>1)"
    by (rule closure_rename[OF H2 finite_Ftv_env])
  have idle: "ssubst_env \<theta> ?\<epsilon>1 = ?\<epsilon>1"
    by (rule ssubst_env_ren_idle[OF ag sn]) (auto simp: clos_vars_def)
  have "ssubst_env \<theta> ?\<epsilon>1 \<triangleright> M : tsubst \<theta> (TEnv H2)" using M \<theta> by (rule Lemma_8)
  then have M': "?\<epsilon>1 \<triangleright> M : TEnv (esubst \<theta> H2)" by (simp only: idle tsubst.simps)
  have MN: "\<epsilon> \<triangleright> Comp M N : TEnv (esubst \<theta> H2)" using N M' by (rule sdtyping.Comp)
  have "closure (esubst \<theta> H2) (Ftv_env \<epsilon>) \<triangleright> L : A" using L le by (rule Lemma_3)
  with MN show ?thesis by (rule sdtyping.Comp)
qed

lemma idl_step:
  assumes M: "\<epsilon> \<triangleright> M : TEnv H" and Id: "closure H (Ftv_env \<epsilon>) \<triangleright> Id : T"
  shows "\<epsilon> \<triangleright> M : T"
proof -
  from Id obtain f where T: "T = TEnv (sinst_env f (closure H (Ftv_env \<epsilon>)))"
    and f: "\<forall>i. valid_ty (f i)"
    by (auto elim: sdtyping_IdE)
  let ?\<theta> = "qsubst (clos_vars H (Ftv_env \<epsilon>)) f"
  have \<theta>: "valid_subst ?\<theta>" using f by (intro valid_qsubst) simp_all
  have "ssubst_env ?\<theta> \<epsilon> \<triangleright> M : tsubst ?\<theta> (TEnv H)" using M \<theta> by (rule Lemma_8)
  then have "\<epsilon> \<triangleright> M : TEnv (esubst ?\<theta> H)" by (simp only: closure_idle tsubst.simps)
  then show ?thesis using T by (simp add: sinst_env_closure)
qed

lemma idr_step:
  assumes Id: "\<epsilon> \<triangleright> Id : TEnv H" and M: "closure H (Ftv_env \<epsilon>) \<triangleright> M : T"
  shows "\<epsilon> \<triangleright> M : T"
proof -
  from Id obtain f where H: "H = sinst_env f \<epsilon>" and f: "\<forall>i. valid_ty (f i)"
    by (auto elim: sdtyping_IdE)
  have "\<epsilon> \<preceq>\<^sub>e closure H (Ftv_env \<epsilon>)" using closure_Id_le[OF f] by (simp only: H)
  with M show ?thesis by (rule Lemma_3)
qed

lemma varref_step:
  assumes M: "\<epsilon> \<triangleright> M : B" and V: "closure (\<lbrace>x : B\<rbrace> H') (Ftv_env \<epsilon>) \<triangleright> Var x : T"
  shows "\<epsilon> \<triangleright> M : T"
proof -
  from V obtain f Ty where f: "\<forall>i. valid_ty (f i)" and Ty: "elookup (\<lbrace>x : B\<rbrace> H') x = Some Ty"
    and T: "T = tsubst (qsubst (clos_vars (\<lbrace>x : B\<rbrace> H') (Ftv_env \<epsilon>)) f) Ty"
    by (rule closure_Var_inv)
  let ?\<theta> = "qsubst (clos_vars (\<lbrace>x : B\<rbrace> H') (Ftv_env \<epsilon>)) f"
  have \<theta>: "valid_subst ?\<theta>" using f by (intro valid_qsubst) simp_all
  have "ssubst_env ?\<theta> \<epsilon> \<triangleright> M : tsubst ?\<theta> B" using M \<theta> by (rule Lemma_8)
  then have "\<epsilon> \<triangleright> M : tsubst ?\<theta> B" by (simp only: closure_idle)
  moreover have "Ty = B" using Ty by simp
  ultimately show ?thesis using T by simp
qed

lemma varskip_step:
  assumes N: "\<epsilon> \<triangleright> N : TEnv (\<lbrace>x : C\<rbrace> H')" and V: "closure (\<lbrace>x : B\<rbrace> H') (Ftv_env \<epsilon>) \<triangleright> Var y : T"
    and xy: "x \<noteq> y"
  shows "\<epsilon> \<triangleright> Comp (Var y) N : T"
proof -
  from V obtain f Ty where f: "\<forall>i. valid_ty (f i)" and Ty: "elookup (\<lbrace>x : B\<rbrace> H') y = Some Ty"
    and T: "T = tsubst (qsubst (clos_vars (\<lbrace>x : B\<rbrace> H') (Ftv_env \<epsilon>)) f) Ty"
    by (rule closure_Var_inv)
  let ?\<theta> = "qsubst (clos_vars (\<lbrace>x : B\<rbrace> H') (Ftv_env \<epsilon>)) f"
  let ?H = "esubst ?\<theta> (\<lbrace>x : C\<rbrace> H')"
  have \<theta>: "valid_subst ?\<theta>" using f by (intro valid_qsubst) simp_all
  have "ssubst_env ?\<theta> \<epsilon> \<triangleright> N : tsubst ?\<theta> (TEnv (\<lbrace>x : C\<rbrace> H'))" using N \<theta> by (rule Lemma_8)
  then have N': "\<epsilon> \<triangleright> N : TEnv ?H" by (simp only: closure_idle tsubst.simps)
  have H: "valid_env ?H" using sdtyping_valid[OF N'] by simp
  have "elookup ?H y = Some T" using Ty T xy by (simp add: elookup_esubst_tonly)
  with H have "closure ?H (Ftv_env \<epsilon>) \<triangleright> Var y : T" by (rule Var_closure)
  with N' show ?thesis by (rule sdtyping.Comp)
qed

lemma beta_step:
  assumes L: "\<epsilon> \<triangleright> L : TEnv H" and Lam: "closure H (Ftv_env \<epsilon>) \<triangleright> Lam x M : A \<rightarrow> B"
    and N: "\<epsilon> \<triangleright> N : A"
  shows "\<epsilon> \<triangleright> Comp M (Extn N x L) : B"
proof -
  let ?F = "Ftv_env \<epsilon>"
  let ?F' = "?F \<union> {\<alpha>. Inl \<alpha> \<in> ftv A}"
  have H: "valid_env H" using sdtyping_valid[OF L] by simp
  have finF': "finite ?F'"
    using finite_sftv[of "smono A"] by (simp add: finite_Inl_vimage)
  obtain \<theta> where \<theta>: "valid_subst \<theta>" and ag: "\<forall>\<beta>. \<beta> \<notin> clos_vars H ?F \<longrightarrow> fst \<theta> \<beta> = TVar \<beta>"
    and sn: "snd \<theta> = (\<lambda>\<rho>. Env fmempty \<rho>)" and le: "closure (esubst \<theta> H) ?F' \<preceq>\<^sub>e closure H ?F"
    by (rule closure_rename[OF H finF'])
  let ?H = "esubst \<theta> H"
  have idle: "ssubst_env \<theta> \<epsilon> = \<epsilon>"
    by (rule ssubst_env_ren_idle[OF ag sn]) (auto simp: clos_vars_def)
  have "ssubst_env \<theta> \<epsilon> \<triangleright> L : tsubst \<theta> (TEnv H)" using L \<theta> by (rule Lemma_8)
  then have L': "\<epsilon> \<triangleright> L : TEnv ?H" by (simp only: idle tsubst.simps)
  have "closure ?H ?F' \<triangleright> Lam x M : A \<rightarrow> B" using Lam le by (rule Lemma_3)
  then obtain c m \<rho> where c: "closure ?H ?F' = SE (fmupd x c m) \<rho>"
    and M: "SE (fmupd x (smono A) m) \<rho> \<triangleright> M : B"
    by (auto elim: sdtyping_LamE)
  have "fmlookup (fmupd x c m) x = map_option (\<lambda>T. sclose_map (clos_map ?H ?F') (smono T)) (elookup ?H x)"
    using c by (rule fmlookup_closure)
  then obtain C where Cx: "elookup ?H x = Some C" by (cases "elookup ?H x") auto
  let ?H' = "env_drop x ?H"
  have Heq: "?H = \<lbrace>x : C\<rbrace> ?H'" using Cx by (simp add: env_ext_drop)
  have xH': "x |\<notin>| edom ?H'" by simp
  have AF': "{\<alpha>. Inl \<alpha> \<in> ftv A} \<subseteq> ?F'" by blast
  have "closure (\<lbrace>x : A\<rbrace> ?H') ?F' \<preceq>\<^sub>e SE (fmupd x (smono A) m) \<rho>"
    using c AF' by (rule closure_Lam_le)
  with M have "closure (\<lbrace>x : A\<rbrace> ?H') ?F' \<triangleright> M : B" by (rule Lemma_3)
  moreover have "closure (\<lbrace>x : A\<rbrace> ?H') ?F \<preceq>\<^sub>e closure (\<lbrace>x : A\<rbrace> ?H') ?F'"
    by (rule closure_gen_inst_mono) blast
  ultimately have M': "closure (\<lbrace>x : A\<rbrace> ?H') ?F \<triangleright> M : B" by (rule Lemma_3)
  have "\<epsilon> \<triangleright> L : TEnv (\<lbrace>x : C\<rbrace> ?H')" using L' by (simp only: Heq[symmetric])
  with N have "\<epsilon> \<triangleright> Extn N x L : TEnv (\<lbrace>x : A\<rbrace> ?H')" using xH' by (rule sdtyping.Extn)
  then show ?thesis using M' by (rule sdtyping.Comp)
qed

lemma beta2_step:
  assumes sep: "separated \<epsilon>" and Lam: "\<epsilon> \<triangleright> Lam x M : A \<rightarrow> B" and N: "\<epsilon> \<triangleright> N : A"
  shows "\<epsilon> \<triangleright> Comp M (Extn N x Id) : B"
proof -
  have v: "valid_senv \<epsilon>" using sdtyping_valid[OF Lam] by simp
  obtain f where f: "\<forall>i. valid_ty (f i)" and le: "closure (sinst_env f \<epsilon>) (Ftv_env \<epsilon>) \<preceq>\<^sub>e \<epsilon>"
    by (rule separated_fresh_inst[OF sep finite_Ftv_env[of \<epsilon>] subset_refl subset_refl])
  have Id: "\<epsilon> \<triangleright> Id : TEnv (sinst_env f \<epsilon>)" using v f by (rule sdtyping.Id)
  have "closure (sinst_env f \<epsilon>) (Ftv_env \<epsilon>) \<triangleright> Lam x M : A \<rightarrow> B" using Lam le by (rule Lemma_3)
  from Id this N show ?thesis by (rule beta_step)
qed

subsection \<open>Lemma 7\<close>

theorem Lemma_7_sep: "M \<rightarrow>\<^sub>e\<^sub>n\<^sub>v M' \<Longrightarrow> separated \<epsilon> \<Longrightarrow> \<epsilon> \<triangleright> M : A \<Longrightarrow> \<epsilon> \<triangleright> M' : A"
proof (induction arbitrary: \<epsilon> A rule: red.induct)
  case (Assoc L M N)
  from Assoc.prems(2) obtain H1 where N: "\<epsilon> \<triangleright> N : TEnv H1"
    and LM: "closure H1 (Ftv_env \<epsilon>) \<triangleright> Comp L M : A"
    by (auto elim: sdtyping_CompE)
  from LM obtain H2 where M: "closure H1 (Ftv_env \<epsilon>) \<triangleright> M : TEnv H2"
    and L: "closure H2 (Ftv_env (closure H1 (Ftv_env \<epsilon>))) \<triangleright> L : A"
    by (auto elim: sdtyping_CompE)
  from N M L show ?case by (rule assoc_step)
next
  case (IdL M)
  from IdL.prems(2) obtain H where M: "\<epsilon> \<triangleright> M : TEnv H" and Id: "closure H (Ftv_env \<epsilon>) \<triangleright> Id : A"
    by (auto elim: sdtyping_CompE)
  from M Id show ?case by (rule idl_step)
next
  case (IdR M)
  from IdR.prems(2) obtain H where Id: "\<epsilon> \<triangleright> Id : TEnv H" and M: "closure H (Ftv_env \<epsilon>) \<triangleright> M : A"
    by (auto elim: sdtyping_CompE)
  from Id M show ?case by (rule idr_step)
next
  case (DExtn M x N L)
  from DExtn.prems(2) obtain H where L: "\<epsilon> \<triangleright> L : TEnv H"
    and E: "closure H (Ftv_env \<epsilon>) \<triangleright> Extn M x N : A"
    by (auto elim: sdtyping_CompE)
  from E obtain B C H' where A: "A = TEnv (\<lbrace>x : B\<rbrace> H')" and M: "closure H (Ftv_env \<epsilon>) \<triangleright> M : B"
    and N: "closure H (Ftv_env \<epsilon>) \<triangleright> N : TEnv (\<lbrace>x : C\<rbrace> H')" and xH': "x |\<notin>| edom H'"
    by (auto elim: sdtyping_ExtnE)
  have "\<epsilon> \<triangleright> Comp M L : B" using L M by (rule sdtyping.Comp)
  moreover have "\<epsilon> \<triangleright> Comp N L : TEnv (\<lbrace>x : C\<rbrace> H')" using L N by (rule sdtyping.Comp)
  ultimately have "\<epsilon> \<triangleright> Extn (Comp M L) x (Comp N L) : TEnv (\<lbrace>x : B\<rbrace> H')"
    using xH' by (rule sdtyping.Extn)
  then show ?case by (simp only: A)
next
  case (VarRef x M N)
  from VarRef.prems(2) obtain H where E: "\<epsilon> \<triangleright> Extn M x N : TEnv H"
    and V: "closure H (Ftv_env \<epsilon>) \<triangleright> Var x : A"
    by (auto elim: sdtyping_CompE)
  from E obtain B H' where H: "H = \<lbrace>x : B\<rbrace> H'" and M: "\<epsilon> \<triangleright> M : B"
    by (auto elim: sdtyping_ExtnE)
  from V have V': "closure (\<lbrace>x : B\<rbrace> H') (Ftv_env \<epsilon>) \<triangleright> Var x : A" by (simp only: H)
  from M V' show ?case by (rule varref_step)
next
  case (VarSkip x y M N)
  from VarSkip.prems(2) obtain H where E: "\<epsilon> \<triangleright> Extn M x N : TEnv H"
    and V: "closure H (Ftv_env \<epsilon>) \<triangleright> Var y : A"
    by (auto elim: sdtyping_CompE)
  from E obtain B C H' where H: "H = \<lbrace>x : B\<rbrace> H'" and N: "\<epsilon> \<triangleright> N : TEnv (\<lbrace>x : C\<rbrace> H')"
    by (auto elim: sdtyping_ExtnE)
  from V have V': "closure (\<lbrace>x : B\<rbrace> H') (Ftv_env \<epsilon>) \<triangleright> Var y : A" by (simp only: H)
  from N V' VarSkip.hyps show ?case by (rule varskip_step)
next
  case (DApp M N L)
  from DApp.prems(2) obtain H where L: "\<epsilon> \<triangleright> L : TEnv H"
    and E: "closure H (Ftv_env \<epsilon>) \<triangleright> App M N : A"
    by (auto elim: sdtyping_CompE)
  from E obtain B where M: "closure H (Ftv_env \<epsilon>) \<triangleright> M : B \<rightarrow> A"
    and N: "closure H (Ftv_env \<epsilon>) \<triangleright> N : B"
    by (auto elim: sdtyping_AppE)
  have "\<epsilon> \<triangleright> Comp M L : B \<rightarrow> A" using L M by (rule sdtyping.Comp)
  moreover have "\<epsilon> \<triangleright> Comp N L : B" using L N by (rule sdtyping.Comp)
  ultimately show ?case by (rule sdtyping.App)
next
  case (Beta1 x M L N)
  from Beta1.prems(2) obtain B where C: "\<epsilon> \<triangleright> Comp (Lam x M) L : B \<rightarrow> A" and N: "\<epsilon> \<triangleright> N : B"
    by (auto elim: sdtyping_AppE)
  from C obtain H where L: "\<epsilon> \<triangleright> L : TEnv H" and Lam: "closure H (Ftv_env \<epsilon>) \<triangleright> Lam x M : B \<rightarrow> A"
    by (auto elim: sdtyping_CompE)
  from L Lam N show ?case by (rule beta_step)
next
  case (Beta2 x M N)
  from Beta2.prems(2) obtain B where Lam: "\<epsilon> \<triangleright> Lam x M : B \<rightarrow> A" and N: "\<epsilon> \<triangleright> N : B"
    by (auto elim: sdtyping_AppE)
  from Beta2.prems(1) Lam N show ?case by (rule beta2_step)
next
  case (AppL M M' N)
  from AppL.prems(2) obtain B where M: "\<epsilon> \<triangleright> M : B \<rightarrow> A" and N: "\<epsilon> \<triangleright> N : B"
    by (auto elim: sdtyping_AppE)
  have "\<epsilon> \<triangleright> M' : B \<rightarrow> A" using AppL.prems(1) M by (rule AppL.IH)
  then show ?case using N by (rule sdtyping.App)
next
  case (AppR N N' M)
  from AppR.prems(2) obtain B where M: "\<epsilon> \<triangleright> M : B \<rightarrow> A" and N: "\<epsilon> \<triangleright> N : B"
    by (auto elim: sdtyping_AppE)
  have "\<epsilon> \<triangleright> N' : B" using AppR.prems(1) N by (rule AppR.IH)
  with M show ?case by (rule sdtyping.App)
next
  case (Lam M M' x)
  from Lam.prems(2) obtain c m \<rho> B C where \<epsilon>: "\<epsilon> = SE (fmupd x c m) \<rho>" and A: "A = B \<rightarrow> C"
    and M: "SE (fmupd x (smono B) m) \<rho> \<triangleright> M : C" and c: "valid_sty c"
    by (auto elim: sdtyping_LamE)
  have "separated (SE (fmupd x c m) \<rho>)" using Lam.prems(1) by (simp only: \<epsilon>)
  then have "separated (SE (fmupd x (smono B) m) \<rho>)" by (rule separated_Lam)
  then have "SE (fmupd x (smono B) m) \<rho> \<triangleright> M' : C" using M by (rule Lam.IH)
  then have "SE (fmupd x c m) \<rho> \<triangleright> Lam x M' : B \<rightarrow> C" using c by (rule sdtyping.Lam)
  then show ?case by (simp only: \<epsilon> A)
next
  case (CompL M M' N)
  from CompL.prems(2) obtain H where N: "\<epsilon> \<triangleright> N : TEnv H" and M: "closure H (Ftv_env \<epsilon>) \<triangleright> M : A"
    by (auto elim: sdtyping_CompE)
  have "closure H (Ftv_env \<epsilon>) \<triangleright> M' : A" using separated_closure M by (rule CompL.IH)
  with N show ?case by (rule sdtyping.Comp)
next
  case (CompR N N' M)
  from CompR.prems(2) obtain H where N: "\<epsilon> \<triangleright> N : TEnv H" and M: "closure H (Ftv_env \<epsilon>) \<triangleright> M : A"
    by (auto elim: sdtyping_CompE)
  have "\<epsilon> \<triangleright> N' : TEnv H" using CompR.prems(1) N by (rule CompR.IH)
  then show ?case using M by (rule sdtyping.Comp)
next
  case (ExtnL M M' x N)
  from ExtnL.prems(2) obtain B C H' where A: "A = TEnv (\<lbrace>x : B\<rbrace> H')" and M: "\<epsilon> \<triangleright> M : B"
    and N: "\<epsilon> \<triangleright> N : TEnv (\<lbrace>x : C\<rbrace> H')" and xH': "x |\<notin>| edom H'"
    by (auto elim: sdtyping_ExtnE)
  have "\<epsilon> \<triangleright> M' : B" using ExtnL.prems(1) M by (rule ExtnL.IH)
  then have "\<epsilon> \<triangleright> Extn M' x N : TEnv (\<lbrace>x : B\<rbrace> H')" using N xH' by (rule sdtyping.Extn)
  then show ?case by (simp only: A)
next
  case (ExtnR N N' M x)
  from ExtnR.prems(2) obtain B C H' where A: "A = TEnv (\<lbrace>x : B\<rbrace> H')" and M: "\<epsilon> \<triangleright> M : B"
    and N: "\<epsilon> \<triangleright> N : TEnv (\<lbrace>x : C\<rbrace> H')" and xH': "x |\<notin>| edom H'"
    by (auto elim: sdtyping_ExtnE)
  have "\<epsilon> \<triangleright> N' : TEnv (\<lbrace>x : C\<rbrace> H')" using ExtnR.prems(1) N by (rule ExtnR.IH)
  with M have "\<epsilon> \<triangleright> Extn M x N' : TEnv (\<lbrace>x : B\<rbrace> H')" using xH' by (rule sdtyping.Extn)
  then show ?case by (simp only: A)
qed

text \<open>Lemma 7 as stated in the paper, for the contexts \<open>collect(\<Gamma>)\<close>.  The separation
  hypothesis of \<open>Lemma_7_sep\<close> cannot be dropped (\<open>Lemma_7_sep_hyp_needed\<close> below).\<close>

theorem Lemma_7:
  assumes "M \<rightarrow>\<^sub>e\<^sub>n\<^sub>v M''" and "qcollect \<Gamma> \<triangleright> M : A"
  shows "qcollect \<Gamma> \<triangleright> M'' : A"
  using assms(1) separated_collect assms(2) by (rule Lemma_7_sep)

subsection \<open>Theorem 2\<close>

text \<open>The proof of the paper: an instance \<open>A\<close> of \<open>\<A>\<close> with fresh type variables for the
  quantified ones is typed by Lemma 6, Lemma 7, Lemma 4 and Lemma 5, and then \<open>\<A>\<close> is
  obtained again by rules TypeGen and EnvGen (note G27).  The fresh variables are
  \<open>fresh_tvar\<close> of the free type variables of \<open>\<Gamma>\<close> and \<open>\<A>\<close>.\<close>

lemma fresh_inst_epinsts:
  "Env (fmmap_keys (\<lambda>x \<sigma>. sinst (\<lambda>i. TVar (h (x, i))) \<sigma>) m) \<rho> \<in> epinsts (EP m \<rho>)"
  unfolding epinsts_def
proof (intro CollectI conjI allI impI)
  show "erow (Env (fmmap_keys (\<lambda>x \<sigma>. sinst (\<lambda>i. TVar (h (x, i))) \<sigma>) m) \<rho>) = eprow (EP m \<rho>)"
    and "edom (Env (fmmap_keys (\<lambda>x \<sigma>. sinst (\<lambda>i. TVar (h (x, i))) \<sigma>) m) \<rho>) = epdom (EP m \<rho>)"
    by simp_all
  fix x \<sigma>
  assume "eplookup (EP m \<rho>) x = Some \<sigma>"
  then have "elookup (Env (fmmap_keys (\<lambda>x \<sigma>. sinst (\<lambda>i. TVar (h (x, i))) \<sigma>) m) \<rho>) x =
      Some (sinst (\<lambda>i. TVar (h (x, i))) \<sigma>)"
    by simp
  moreover have "sinst (\<lambda>i. TVar (h (x, i))) \<sigma> \<in> sinsts \<sigma>"
    by (rule sinst_in_sinsts) simp
  ultimately show "\<exists>A. elookup (Env (fmmap_keys (\<lambda>x \<sigma>. sinst (\<lambda>i. TVar (h (x, i))) \<sigma>) m) \<rho>) x = Some A
      \<and> A \<in> sinsts \<sigma>"
    by blast
qed

lemma mltyping_regen:
  assumes M: "\<Gamma> \<turnstile> M : ug (smono (sinst (\<lambda>i. TVar (h i)) \<sigma>))"
    and h: "h = fresh_tvar (Ftv \<sigma> \<union> Ftv_ep \<Gamma>)"
  shows "\<Gamma> \<turnstile> M : ug \<sigma>"
proof -
  define X where "X = Ftv \<sigma> \<union> Ftv_ep \<Gamma>"
  define g where "g \<beta> = (if \<beta> \<in> range h then Some (inv h \<beta>) else None)" for \<beta>
  have hX: "h i \<notin> X" for i
    unfolding h X_def by (rule fresh_tvar_notin) simp
  have injh: "inj h"
    by (simp add: h inj_fresh_tvar)
  have ghi: "g (h i) = Some i" for i
    using injh by (simp add: g_def)
  have "\<Gamma> \<turnstile> M : ug (sclose_map g (smono (sinst (\<lambda>i. TVar (h i)) \<sigma>)))"
    using M
  proof (rule mltyping_TypeGen_map)
    show "inj_on g (dom g \<inter> Ftv (smono (sinst (\<lambda>i. TVar (h i)) \<sigma>)))"
    proof (rule inj_onI)
      fix \<beta>\<^sub>1 \<beta>\<^sub>2
      assume b1: "\<beta>\<^sub>1 \<in> dom g \<inter> Ftv (smono (sinst (\<lambda>i. TVar (h i)) \<sigma>))"
        and b2: "\<beta>\<^sub>2 \<in> dom g \<inter> Ftv (smono (sinst (\<lambda>i. TVar (h i)) \<sigma>))" and eq: "g \<beta>\<^sub>1 = g \<beta>\<^sub>2"
      have "\<beta> \<in> range h" if "\<beta> \<in> dom g" for \<beta>
        using that by (auto simp: g_def split: if_splits)
      with b1 b2 obtain i\<^sub>1 i\<^sub>2 where "\<beta>\<^sub>1 = h i\<^sub>1" "\<beta>\<^sub>2 = h i\<^sub>2" by blast
      with eq ghi show "\<beta>\<^sub>1 = \<beta>\<^sub>2" by simp
    qed
    show "\<alpha> \<notin> Ftv_ep \<Gamma>" if "\<alpha> \<in> dom g" for \<alpha>
      using that hX by (auto simp: g_def X_def split: if_splits)
  qed simp
  moreover have "sclose_map g (smono (sinst (\<lambda>i. TVar (h i)) \<sigma>)) = srename (\<lambda>i. i) \<sigma>"
  proof (rule sclose_map_sinst_rename)
    show "g \<beta> = None" if "\<beta> \<in> Ftv \<sigma>" for \<beta>
      using that hX by (auto simp: g_def X_def)
  qed (rule ghi)
  ultimately show ?thesis by simp
qed

lemma mltyping_regen_env:
  assumes M: "\<Gamma> \<turnstile> M : UEnv (ep_mono (Env (fmmap_keys (\<lambda>x \<sigma>. sinst (\<lambda>i. TVar (h (x, i))) \<sigma>) m) \<rho>))"
    and h: "h = (\<lambda>p. fresh_tvar (Ftv_ep \<Gamma> \<union> Ftv_ep (EP m \<rho>)) (prod_encode p))"
  shows "\<Gamma> \<turnstile> M : UEnv (EP m \<rho>)"
proof -
  define X where "X = Ftv_ep \<Gamma> \<union> Ftv_ep (EP m \<rho>)"
  have finX: "finite X" unfolding X_def by (intro finite_UnI finite_Ftv_ep)
  have hX: "h p \<notin> X" for p
    unfolding h using finX unfolding X_def by (rule fresh_tvar_notin)
  have injh: "inj h"
  proof (rule injI)
    fix p q
    assume "h p = h q"
    then have "fresh_tvar X (prod_encode p) = fresh_tvar X (prod_encode q)" by (simp add: h X_def)
    then have "prod_encode p = prod_encode q" by (rule injD[OF inj_fresh_tvar])
    then show "p = q" by simp
  qed
  have inj_x: "inj (\<lambda>i. h (x, i))" for x
  proof (rule injI)
    fix i j
    assume "h (x, i) = h (x, j)"
    then have "(x, i) = (x, j)" by (rule injD[OF injh])
    then show "i = j" by simp
  qed
  define gs where "gs x \<beta> = (if \<beta> \<in> range (\<lambda>i. h (x, i)) then Some (inv (\<lambda>i. h (x, i)) \<beta>) else None)"
    for x \<beta>
  have gsh: "gs x (h (x, i)) = Some i" for x i
  proof -
    have "h (x, i) \<in> range (\<lambda>i. h (x, i))" by blast
    moreover have "inv (\<lambda>i. h (x, i)) (h (x, i)) = i"
      using inv_f_f[OF inj_x[of x], of i] by simp
    ultimately show ?thesis by (simp add: gs_def)
  qed
  have gs_dom: "\<exists>i. \<beta> = h (x, i)" if "\<beta> \<in> dom (gs x)" for x \<beta>
    using that by (auto simp: gs_def split: if_splits)
  have Ftv_m: "Ftv \<tau> \<subseteq> X" if "fmlookup m y = Some \<tau>" for y \<tau>
    using that Ftv_ep_lookup[of "EP m \<rho>" y \<tau>] by (auto simp: X_def)
  let ?m' = "fmmap_keys (\<lambda>x \<sigma>. smono (sinst (\<lambda>i. TVar (h (x, i))) \<sigma>)) m"
  have em: "ep_mono (Env (fmmap_keys (\<lambda>x \<sigma>. sinst (\<lambda>i. TVar (h (x, i))) \<sigma>) m) \<rho>) = EP ?m' \<rho>"
  proof -
    have "fmmap smono (fmmap_keys (\<lambda>x \<sigma>. sinst (\<lambda>i. TVar (h (x, i))) \<sigma>) m) = ?m'"
      by (rule fmap_ext) (simp add: option.map_comp o_def)
    then show ?thesis by (simp add: ep_mono_def)
  qed
  have M': "\<Gamma> \<turnstile> M : UEnv (EP ?m' \<rho>)" using M by (simp only: em)
  have "\<Gamma> \<turnstile> M : UEnv (EP (fmmap_keys (\<lambda>x \<sigma>. sclose_map (gs x) \<sigma>) ?m') \<rho>)"
    using M'
  proof (rule mltyping_EnvGen_all)
    fix x \<sigma>'
    assume "fmlookup ?m' x = Some \<sigma>'"
    show "inj_on (gs x) (dom (gs x) \<inter> Ftv \<sigma>')"
    proof (rule inj_onI)
      fix \<beta>1 \<beta>2
      assume b1: "\<beta>1 \<in> dom (gs x) \<inter> Ftv \<sigma>'" and b2: "\<beta>2 \<in> dom (gs x) \<inter> Ftv \<sigma>'"
        and eq: "gs x \<beta>1 = gs x \<beta>2"
      from b1 obtain i1 where i1: "\<beta>1 = h (x, i1)" using gs_dom by blast
      from b2 obtain i2 where i2: "\<beta>2 = h (x, i2)" using gs_dom by blast
      from eq have "i1 = i2" by (simp add: i1 i2 gsh)
      with i1 i2 show "\<beta>1 = \<beta>2" by simp
    qed
  next
    fix x \<sigma>' \<alpha>
    assume x: "fmlookup ?m' x = Some \<sigma>'" and \<alpha>d: "\<alpha> \<in> dom (gs x)" and \<alpha>F: "\<alpha> \<in> Ftv \<sigma>'"
    from \<alpha>d obtain i where \<alpha>: "\<alpha> = h (x, i)" using gs_dom by blast
    show "\<alpha> \<notin> Ftv_ep \<Gamma> \<and> (\<forall>y \<tau>'. y \<noteq> x \<longrightarrow> fmlookup ?m' y = Some \<tau>' \<longrightarrow> \<alpha> \<notin> Ftv \<tau>')"
    proof (intro conjI allI impI)
      show "\<alpha> \<notin> Ftv_ep \<Gamma>" using hX[of "(x, i)"] \<alpha> by (auto simp: X_def)
      fix y \<tau>'
      assume yx: "y \<noteq> x" and y: "fmlookup ?m' y = Some \<tau>'"
      then obtain \<tau> where ym: "fmlookup m y = Some \<tau>"
        and \<tau>': "\<tau>' = smono (sinst (\<lambda>j. TVar (h (y, j))) \<tau>)"
        by auto
      have "Ftv \<tau>' \<subseteq> Ftv \<tau> \<union> (\<lambda>j. h (y, j)) ` sbnd \<tau>"
        unfolding \<tau>' by (rule Ftv_sinst_fresh)
      moreover have "\<alpha> \<notin> Ftv \<tau>" using Ftv_m[OF ym] hX[of "(x, i)"] \<alpha> by blast
      moreover have "\<alpha> \<notin> (\<lambda>j. h (y, j)) ` sbnd \<tau>"
      proof
        assume "\<alpha> \<in> (\<lambda>j. h (y, j)) ` sbnd \<tau>"
        then obtain j where j: "\<alpha> = h (y, j)" by blast
        with \<alpha> have "h (x, i) = h (y, j)" by simp
        then have "(x, i) = (y, j)" by (rule injD[OF injh])
        with yx show False by simp
      qed
      ultimately show "\<alpha> \<notin> Ftv \<tau>'" by blast
    qed
  next
    fix x \<sigma>' \<alpha> i
    assume "fmlookup ?m' x = Some \<sigma>'"
    then show "i \<notin> sbnd \<sigma>'" by auto
  qed
  moreover have "fmmap_keys (\<lambda>x \<sigma>. sclose_map (gs x) \<sigma>) ?m' = m"
  proof (rule fmap_ext)
    fix x
    show "fmlookup (fmmap_keys (\<lambda>x \<sigma>. sclose_map (gs x) \<sigma>) ?m') x = fmlookup m x"
    proof (cases "fmlookup m x")
      case (Some \<sigma>)
      have "sclose_map (gs x) (smono (sinst (\<lambda>i. TVar (h (x, i))) \<sigma>)) = srename (\<lambda>i. i) \<sigma>"
      proof (rule sclose_map_sinst_rename)
        show "gs x (h (x, i)) = Some i" for i by (rule gsh)
        show "gs x \<beta> = None" if "\<beta> \<in> Ftv \<sigma>" for \<beta>
        proof -
          have "\<beta> \<notin> range (\<lambda>i. h (x, i))" using that Ftv_m[OF Some] hX by blast
          then show ?thesis by (simp add: gs_def)
        qed
      qed
      with Some show ?thesis by simp
    qed simp
  qed
  ultimately show ?thesis by simp
qed

theorem Theorem_2:
  assumes red: "M \<rightarrow>\<^sub>e\<^sub>n\<^sub>v M'" and M: "\<Gamma> \<turnstile> M : \<A>"
  shows "\<Gamma> \<turnstile> M' : \<A>"
proof -
  have inst_ty: "\<Gamma> \<turnstile> M' : ug (smono T)" if T: "T \<in> uinsts \<A>" for T
  proof -
    from M T have "qcollect \<Gamma> \<triangleright> M : T" by (rule Lemma_6_inst)
    with red separated_collect have "qcollect \<Gamma> \<triangleright> M' : T" by (rule Lemma_7_sep)
    then have "dist (qcollect \<Gamma>) \<turnstile> M' : ug (smono T)" by (rule Lemma_4)
    then show ?thesis by (simp only: Lemma_5)
  qed
  have can: "ucanon \<A> = \<A>" using M by (rule mltyping_ucanon)
  show ?thesis
  proof (cases \<A>)
    case (UGen \<sigma>)
    define h where "h = fresh_tvar (Ftv \<sigma> \<union> Ftv_ep \<Gamma>)"
    have "sinst (\<lambda>i. TVar (h i)) \<sigma> \<in> sinsts \<sigma>" by (rule sinst_in_sinsts) simp
    then have "sinst (\<lambda>i. TVar (h i)) \<sigma> \<in> uinsts \<A>" using UGen by simp
    then have "\<Gamma> \<turnstile> M' : ug (smono (sinst (\<lambda>i. TVar (h i)) \<sigma>))" by (rule inst_ty)
    then have "\<Gamma> \<turnstile> M' : ug \<sigma>" using h_def by (rule mltyping_regen)
    moreover have "ug \<sigma> = \<A>" using can UGen by (simp add: ug_def)
    ultimately show ?thesis by simp
  next
    case (UEnv \<Gamma>')
    obtain m \<rho> where \<Gamma>': "\<Gamma>' = EP m \<rho>" by (cases \<Gamma>')
    define h where "h = (\<lambda>p. fresh_tvar (Ftv_ep \<Gamma> \<union> Ftv_ep (EP m \<rho>)) (prod_encode p))"
    let ?E = "Env (fmmap_keys (\<lambda>x \<sigma>. sinst (\<lambda>i. TVar (h (x, i))) \<sigma>) m) \<rho>"
    have "TEnv ?E \<in> uinsts \<A>"
      using UEnv \<Gamma>' fresh_inst_epinsts[of h m \<rho>] by auto
    then have "\<Gamma> \<turnstile> M' : ug (smono (TEnv ?E))" by (rule inst_ty)
    then have "\<Gamma> \<turnstile> M' : UEnv (ep_mono ?E)" by (simp only: smono.simps ug_smono_env)
    then have "\<Gamma> \<turnstile> M' : UEnv (EP m \<rho>)" using h_def by (rule mltyping_regen_env)
    then show ?thesis using UEnv \<Gamma>' by simp
  qed
qed

corollary Theorem_2_steps:
  assumes "M \<rightarrow>\<^sub>e\<^sub>n\<^sub>v\<^sup>* M'" and "\<Gamma> \<turnstile> M : \<A>"
  shows "\<Gamma> \<turnstile> M' : \<A>"
  using assms by (induction rule: rtranclp_induct) (auto intro: Theorem_2)

corollary Lemma_7_steps:
  assumes "M \<rightarrow>\<^sub>e\<^sub>n\<^sub>v\<^sup>* M''" and "qcollect \<Gamma> \<triangleright> M : A"
  shows "qcollect \<Gamma> \<triangleright> M'' : A"
  using assms by (induction rule: rtranclp_induct) (auto intro: Lemma_7)

text \<open>The two examples of the proof of Theorem 2.  For the general polytype
  \<open>\<forall>\<alpha>.\<forall>\<beta>.{x : \<alpha> \<rightarrow> \<alpha>}{y : \<beta>}\<rho>\<close> (with the indices 0 and 1 for \<open>\<alpha>\<close> and \<open>\<beta>\<close>) the instance is
  \<open>{x : \<alpha>' \<rightarrow> \<alpha>'}{y : \<beta>'}\<rho>\<close> with \<open>\<alpha>' = h 0\<close> and \<open>\<beta>' = h 1\<close>; for the environment polytype
  \<open>{x : \<forall>\<alpha>.\<alpha> \<rightarrow> \<alpha>}{y : \<forall>\<alpha>.\<gamma> \<rightarrow> \<alpha>}\<rho>\<close> it is \<open>{x : \<alpha>' \<rightarrow> \<alpha>'}{y : \<gamma> \<rightarrow> \<alpha>''}\<rho>\<close> with
  \<open>\<alpha>' = h (x, 0)\<close> and \<open>\<alpha>'' = h (y, 0)\<close> (note G27).  In the proof of Theorem 2, \<open>h\<close> is injective
  and its values are not free in \<open>\<Gamma>\<close> and \<open>\<A>\<close>.\<close>

lemma example_4_2_inst_gen:
  "sinst (\<lambda>i. TVar (h i)) (SEnv (SE (fmupd x (SFun (SBnd 0) (SBnd 0)) (fmupd y (SBnd 1) fmempty)) \<rho>)) =
    TEnv (\<lbrace>x : TVar (h 0) \<rightarrow> TVar (h 0)\<rbrace> \<lbrace>y : TVar (h 1)\<rbrace> Env fmempty \<rho>)"
  by (simp add: fmmap_fmupd)

lemma example_4_2_inst_env:
  "Env (fmmap_keys (\<lambda>z \<sigma>. sinst (\<lambda>i. TVar (h (z, i))) \<sigma>)
      (fmupd x (SFun (SBnd 0) (SBnd 0)) (fmupd y (SFun (SVar \<gamma>) (SBnd 0)) fmempty))) \<rho> =
    \<lbrace>x : TVar (h (x, 0)) \<rightarrow> TVar (h (x, 0))\<rbrace> \<lbrace>y : TVar \<gamma> \<rightarrow> TVar (h (y, 0))\<rbrace> Env fmempty \<rho>"
  by (simp add: fmmap_keys_fmupd')

subsection \<open>The reductions of Section 3.3\<close>

text \<open>The first binding of \<open>x\<close> in \<open>(z/x)\<cdot>(y/x)\<cdot>id\<close> is reached by rule VarRef.\<close>

lemma example_3_3_VarRef: "Comp (Var x) (Extn (Var z) x (Extn (Var y) x Id)) \<rightarrow>\<^sub>e\<^sub>n\<^sub>v Var z"
  by (rule red.VarRef)

text \<open>The term \<open>(\<lambda>e.(f f) \<circ> e)((\<lambda>f.id)(\<lambda>x.x))\<close> reduces to \<open>(f f) \<circ> ((\<lambda>f.id)(\<lambda>x.x))\<close>, by
  Beta2, Assoc and VarRef (in the environment of CompR).\<close>

lemma example_3_3_env_arg_red:
  "App (Lam e (Comp (App (Var f) (Var f)) (Var e))) (App (Lam f Id) (Lam x (Var x))) \<rightarrow>\<^sub>e\<^sub>n\<^sub>v\<^sup>*
    Comp (App (Var f) (Var f)) (App (Lam f Id) (Lam x (Var x)))"
proof -
  let ?N = "App (Lam f Id) (Lam x (Var x))"
  let ?P = "App (Var f) (Var f)"
  have 1: "App (Lam e (Comp ?P (Var e))) ?N \<rightarrow>\<^sub>e\<^sub>n\<^sub>v Comp (Comp ?P (Var e)) (Extn ?N e Id)"
    by (rule red.Beta2)
  have 2: "Comp (Comp ?P (Var e)) (Extn ?N e Id) \<rightarrow>\<^sub>e\<^sub>n\<^sub>v Comp ?P (Comp (Var e) (Extn ?N e Id))"
    by (rule red.Assoc)
  have 3: "Comp ?P (Comp (Var e) (Extn ?N e Id)) \<rightarrow>\<^sub>e\<^sub>n\<^sub>v Comp ?P ?N"
    by (rule red.CompR) (rule red.VarRef)
  from 1 2 3 show ?thesis
    by (blast intro: rtranclp.rtrancl_into_rtrancl)
qed

text \<open>The term is not typable: the environment \<open>e\<close> is a \<open>\<lambda>\<close>-bound variable with a monotype, so
  its type variables occur in the context and the closure quantifies none of them; then
  \<open>f f\<close> would need \<open>B \<rightarrow> T = B\<close>.  The proof uses Lemma 6 and the inversion of \<open>\<triangleright>\<close>.  Its reduct
  is typable (theorem \<open>example_3_3\<close> of theory \<open>ML_Typing\<close>), so subject expansion fails
  (\<open>example_3_3_no_subject_expansion\<close> below).

  The induction for \<open>fun_neq_self\<close> is over the mutually recursive types \<open>ty\<close> and \<open>envty\<close>;
  the statement for \<open>envty\<close> is trivial.\<close>

lemma fun_neq_self_aux: "\<forall>B. A \<rightarrow> B \<noteq> A" and "(E::envty) = E"
  by (induction A and E) auto

lemma fun_neq_self: "A \<rightarrow> B \<noteq> A"
  using fun_neq_self_aux(1) by blast

lemma env_arg_body_untypable:
  assumes "SE (fmupd e (smono A) m) \<rho> \<triangleright> Comp (App (Var f) (Var f)) (Var e) : T"
  shows False
proof -
  let ?\<epsilon> = "SE (fmupd e (smono A) m) \<rho>"
  from assms obtain H where V: "?\<epsilon> \<triangleright> Var e : TEnv H"
    and P: "closure H (Ftv_env ?\<epsilon>) \<triangleright> App (Var f) (Var f) : T"
    by (auto elim: sdtyping_CompE)
  have lkA: "fmlookup (fmupd e (smono A) m) e = Some (smono A)" by simp
  obtain g where "\<forall>i. valid_ty (g i)" and "TEnv H = sinst g (smono A)"
    by (rule sdtyping_Var_inst[OF V lkA])
  then have AH: "A = TEnv H" by simp
  have sub: "{\<alpha>. Inl \<alpha> \<in> ftv_env H} \<subseteq> Ftv_env ?\<epsilon>"
  proof
    fix \<alpha>
    assume "\<alpha> \<in> {\<alpha>. Inl \<alpha> \<in> ftv_env H}"
    then have "\<alpha> \<in> Ftv (smono A)" using AH by (simp add: Ftv_smono Ftv_env_smono)
    moreover have "fmlookup (fmupd e (smono A) m) e = Some (smono A)" by simp
    then have "smono A \<in> fmran' (fmupd e (smono A) m)" by (rule fmran'I)
    ultimately show "\<alpha> \<in> Ftv_env ?\<epsilon>" by auto
  qed
  have none: "clos_vars H (Ftv_env ?\<epsilon>) = {}"
  proof (rule ccontr)
    assume "clos_vars H (Ftv_env ?\<epsilon>) \<noteq> {}"
    then obtain \<alpha> where \<alpha>: "\<alpha> \<in> clos_vars H (Ftv_env ?\<epsilon>)" by blast
    then have "Inl \<alpha> \<in> ftv_env H" by (rule clos_vars_Ftv)
    with sub have "\<alpha> \<in> Ftv_env ?\<epsilon>" by blast
    with \<alpha> show False by (simp add: clos_vars_def)
  qed
  have cl: "closure H (Ftv_env ?\<epsilon>) = smono_env H"
    unfolding closure_def by (rule sclose_map_env_idle) (simp only: clos_map_def none empty_iff if_False)
  have P': "smono_env H \<triangleright> App (Var f) (Var f) : T" using P by (simp only: cl)
  then obtain B where F1: "smono_env H \<triangleright> Var f : B \<rightarrow> T" and F2: "smono_env H \<triangleright> Var f : B"
    by (auto elim: sdtyping_AppE)
  have lk: "C = the (elookup H f)" if C: "smono_env H \<triangleright> Var f : C" for C
  proof -
    obtain n \<rho>' where H: "H = Env n \<rho>'" by (cases H)
    from C H have "SE (fmmap smono n) \<rho>' \<triangleright> Var f : C" by simp
    then obtain \<sigma>' g where C\<sigma>: "C = sinst g \<sigma>'" and lk: "fmlookup (fmmap smono n) f = Some \<sigma>'"
      by (auto elim: sdtyping_SE_VarE)
    from lk obtain Tf where Tf: "fmlookup n f = Some Tf" and \<sigma>': "\<sigma>' = smono Tf"
      by (cases "fmlookup n f") auto
    from C\<sigma> \<sigma>' have "C = Tf" by simp
    with H Tf show ?thesis by simp
  qed
  from lk[OF F1] lk[OF F2] have "B \<rightarrow> T = B" by simp
  with fun_neq_self show False by blast
qed

theorem example_3_3_env_arg_untypable:
  "\<not> \<Gamma> \<turnstile> App (Lam e (Comp (App (Var f) (Var f)) (Var e))) N : \<A>"
proof
  assume M: "\<Gamma> \<turnstile> App (Lam e (Comp (App (Var f) (Var f)) (Var e))) N : \<A>"
  obtain T where T: "T \<in> uinsts \<A>" using uinsts_nonempty by blast
  from M T have "qcollect \<Gamma> \<triangleright> App (Lam e (Comp (App (Var f) (Var f)) (Var e))) N : T"
    by (rule Lemma_6_inst)
  then obtain A where "qcollect \<Gamma> \<triangleright> Lam e (Comp (App (Var f) (Var f)) (Var e)) : A \<rightarrow> T"
    by (auto elim: sdtyping_AppE)
  then obtain m \<rho> B where "SE (fmupd e (smono B) m) \<rho> \<triangleright> Comp (App (Var f) (Var f)) (Var e) : T"
    by (auto elim: sdtyping_LamE)
  then show False by (rule env_arg_body_untypable)
qed

text \<open>Subject expansion fails (formalization only): the term reduces to the term of theorem
  \<open>example_3_3\<close> of theory \<open>ML_Typing\<close>, which is typable, but it is not typable itself.\<close>

corollary example_3_3_no_subject_expansion:
  fixes e :: var and \<gamma>\<^sub>1 \<gamma>\<^sub>2 :: tvar
  assumes "f \<noteq> x" and "f |\<in>| pvar \<rho>" and "x |\<in>| pvar \<rho>"
  defines "M \<equiv> App (Lam e (Comp (App (Var f) (Var f)) (Var e))) (App (Lam f Id) (Lam x (Var x)))"
    and "M' \<equiv> Comp (App (Var f) (Var f)) (App (Lam f Id) (Lam x (Var x)))"
    and "\<Gamma> \<equiv> \<lblot>f : SVar \<gamma>\<^sub>1\<rblot> \<lblot>x : SVar \<gamma>\<^sub>2\<rblot> eprho \<rho>"
  shows "M \<rightarrow>\<^sub>e\<^sub>n\<^sub>v\<^sup>* M'" and "\<Gamma> \<turnstile> M' : ug (smono (TVar \<alpha>' \<rightarrow> TVar \<alpha>'))" and "\<not> \<Gamma> \<turnstile> M : \<A>"
proof -
  show "M \<rightarrow>\<^sub>e\<^sub>n\<^sub>v\<^sup>* M'" unfolding M_def M'_def by (rule example_3_3_env_arg_red)
  have "\<gamma>\<^sub>1 + \<gamma>\<^sub>2 + 1 \<noteq> \<gamma>\<^sub>1" and "\<gamma>\<^sub>1 + \<gamma>\<^sub>2 + 1 \<noteq> \<gamma>\<^sub>2" by simp_all
  with assms(1-3) show "\<Gamma> \<turnstile> M' : ug (smono (TVar \<alpha>' \<rightarrow> TVar \<alpha>'))"
    unfolding \<Gamma>_def M'_def by (rule example_3_3)
  show "\<not> \<Gamma> \<turnstile> M : \<A>" unfolding M_def by (rule example_3_3_env_arg_untypable)
qed

subsection \<open>The separation hypothesis of Lemma 7\<close>

text \<open>Formalization only.  Lemma 7 fails for an outermost-quantified environment type whose
  bindings share an index.  \<open>\<epsilon> = \<forall>\<alpha>.{z : \<delta>}{f : \<alpha> \<rightarrow> \<alpha>}{g : \<alpha> \<rightarrow> \<alpha>}\<rho>\<close> types the redex
  \<open>(\<lambda>z. f f) g\<close> of rule Beta2 with \<open>\<gamma> \<rightarrow> \<gamma>\<close>, since \<open>f\<close> is used at two instances of the shared
  index.  The reduct \<open>(f f) \<circ> ((g/z)\<cdot>id)\<close> has no type: rule Id gives \<open>f\<close> and \<open>g\<close> one type \<open>B\<close>,
  the closure quantifies none of its type variables, since each of them occurs in the bindings
  of both \<open>f\<close> and \<open>g\<close>, and then \<open>f f\<close> would need \<open>B \<rightarrow> T = B\<close>.  The reduct is typable under
  \<open>dist(\<epsilon>)\<close> in \<open>\<turnstile>\<close> (Lemma 4 and Theorem 2) and under \<open>collect(dist(\<epsilon>))\<close> in \<open>\<triangleright>\<close> (Lemma 6),
  so for this \<open>\<epsilon>\<close> the converse of Lemma 4 fails as well.  The contexts \<open>collect(\<Gamma>)\<close> of
  Lemma 7 in the paper are separated (\<open>Lemma_7\<close>).\<close>

definition eps_shared :: "var \<Rightarrow> var \<Rightarrow> var \<Rightarrow> tvar \<Rightarrow> evar \<Rightarrow> senv" where
  "eps_shared f g z \<delta> \<rho> = SE (fmupd z (SVar \<delta>) (fmupd f (SFun (SBnd 0) (SBnd 0))
     (fmupd g (SFun (SBnd 0) (SBnd 0)) fmempty))) \<rho>"

lemma sd_Var':
  "fmlookup m x = Some \<sigma> \<Longrightarrow> valid_senv (SE m \<rho>) \<Longrightarrow> \<forall>i. valid_ty (h i) \<Longrightarrow> T = sinst h \<sigma> \<Longrightarrow>
    SE m \<rho> \<triangleright> Var x : T"
  using sdtyping.Var by blast

context
  fixes f g z :: var and \<rho> :: evar and \<delta> \<beta> \<gamma> :: tvar
  assumes vars: "distinct [f, g, z]" and pv: "{|f, g, z|} |\<subseteq>| pvar \<rho>"
begin

lemma shared_typing:
  "eps_shared f g z \<delta> \<rho> \<triangleright> App (Lam z (App (Var f) (Var f))) (Var g) : TVar \<gamma> \<rightarrow> TVar \<gamma>"
proof -
  have neq: "f \<noteq> g" "f \<noteq> z" "g \<noteq> z" "g \<noteq> f" "z \<noteq> f" "z \<noteq> g" using vars by auto
  have pvs: "f |\<in>| pvar \<rho>" "g |\<in>| pvar \<rho>" "z |\<in>| pvar \<rho>" using pv by auto
  let ?m0 = "fmupd f (SFun (SBnd 0) (SBnd 0)) (fmupd g (SFun (SBnd 0) (SBnd 0)) fmempty)"
  let ?A = "TVar \<beta> \<rightarrow> TVar \<beta>"
  let ?c = "SE (fmupd z (smono ?A) ?m0) \<rho>"
  have vc: "valid_senv ?c" using pvs by auto
  have lkf: "fmlookup (fmupd z (smono ?A) ?m0) f = Some (SFun (SBnd 0) (SBnd 0))" using neq by simp
  have f1: "?c \<triangleright> Var f : (TVar \<gamma> \<rightarrow> TVar \<gamma>) \<rightarrow> (TVar \<gamma> \<rightarrow> TVar \<gamma>)"
    using lkf vc by (rule sd_Var'[where h = "\<lambda>_. TVar \<gamma> \<rightarrow> TVar \<gamma>"]) simp_all
  have f2: "?c \<triangleright> Var f : TVar \<gamma> \<rightarrow> TVar \<gamma>"
    using lkf vc by (rule sd_Var'[where h = "\<lambda>_. TVar \<gamma>"]) simp_all
  have body: "?c \<triangleright> App (Var f) (Var f) : TVar \<gamma> \<rightarrow> TVar \<gamma>"
    using f1 f2 by (rule sdtyping.App)
  have lam: "SE (fmupd z (SVar \<delta>) ?m0) \<rho> \<triangleright> Lam z (App (Var f) (Var f)) : ?A \<rightarrow> (TVar \<gamma> \<rightarrow> TVar \<gamma>)"
    using body by (rule sdtyping.Lam) simp
  have ve: "valid_senv (SE (fmupd z (SVar \<delta>) ?m0) \<rho>)" using pvs by auto
  have lkg: "fmlookup (fmupd z (SVar \<delta>) ?m0) g = Some (SFun (SBnd 0) (SBnd 0))" using neq by simp
  have arg: "SE (fmupd z (SVar \<delta>) ?m0) \<rho> \<triangleright> Var g : ?A"
    using lkg ve by (rule sd_Var'[where h = "\<lambda>_. TVar \<beta>"]) simp_all
  from lam arg have "SE (fmupd z (SVar \<delta>) ?m0) \<rho> \<triangleright> App (Lam z (App (Var f) (Var f))) (Var g) :
      TVar \<gamma> \<rightarrow> TVar \<gamma>"
    by (rule sdtyping.App)
  then show ?thesis by (simp only: eps_shared_def)
qed

lemma shared_reduct_untypable:
  "\<not> eps_shared f g z \<delta> \<rho> \<triangleright> Comp (App (Var f) (Var f)) (Extn (Var g) z Id) : T"
proof
  have neq: "f \<noteq> g" "f \<noteq> z" "g \<noteq> z" "g \<noteq> f" "z \<noteq> f" "z \<noteq> g" using vars by auto
  let ?m = "fmupd z (SVar \<delta>) (fmupd f (SFun (SBnd 0) (SBnd 0)) (fmupd g (SFun (SBnd 0) (SBnd 0)) fmempty))"
  let ?\<epsilon> = "eps_shared f g z \<delta> \<rho>"
  assume "?\<epsilon> \<triangleright> Comp (App (Var f) (Var f)) (Extn (Var g) z Id) : T"
  then obtain H where N: "?\<epsilon> \<triangleright> Extn (Var g) z Id : TEnv H"
    and P: "closure H (Ftv_env ?\<epsilon>) \<triangleright> App (Var f) (Var f) : T"
    by (auto elim: sdtyping_CompE)
  from N obtain A' C H' where H: "H = \<lbrace>z : A'\<rbrace> H'" and idt: "?\<epsilon> \<triangleright> Id : TEnv (\<lbrace>z : C\<rbrace> H')"
    by (auto elim: sdtyping_ExtnE)
  from idt obtain h where hh: "\<lbrace>z : C\<rbrace> H' = sinst_env h ?\<epsilon>"
    by (auto elim: sdtyping_IdE)
  have hh': "\<lbrace>z : C\<rbrace> H' = Env (fmmap (sinst h) ?m) \<rho>"
    using hh by (simp add: eps_shared_def)
  have lk: "elookup H y = Some (h 0 \<rightarrow> h 0)" if y: "y = f \<or> y = g" for y
  proof -
    have yz: "y \<noteq> z" using y neq by auto
    have "elookup (\<lbrace>z : C\<rbrace> H') y = elookup (Env (fmmap (sinst h) ?m) \<rho>) y" using hh' by simp
    then have "elookup H' y = Some (h 0 \<rightarrow> h 0)"
      using yz y neq by auto
    then show ?thesis using H yz by simp
  qed
  let ?F = "Ftv_env ?\<epsilon>"
  let ?B0 = "h 0 \<rightarrow> h 0"
  have noQ: "\<beta>' \<notin> clos_vars H ?F" if \<beta>': "Inl \<beta>' \<in> ftv ?B0" for \<beta>'
  proof
    assume "\<beta>' \<in> clos_vars H ?F"
    then have "\<exists>!y. \<exists>B. elookup H y = Some B \<and> Inl \<beta>' \<in> ftv B" by (simp add: clos_vars_def)
    then obtain y0 where uniq: "\<And>y. (\<exists>B. elookup H y = Some B \<and> Inl \<beta>' \<in> ftv B) \<Longrightarrow> y = y0"
      by (elim ex1E) blast
    have lf: "elookup H f = Some ?B0" using lk by blast
    have lg: "elookup H g = Some ?B0" using lk by blast
    have "f = y0" by (rule uniq) (use lf \<beta>' in blast)
    moreover have "g = y0" by (rule uniq) (use lg \<beta>' in blast)
    ultimately show False using neq by simp
  qed
  have idle: "tsubst (qsubst (clos_vars H ?F) k) ?B0 = ?B0" for k
  proof -
    have "sagree (qsubst (clos_vars H ?F) k) id_subst (ftv ?B0)"
      unfolding sagree_def
    proof (intro conjI allI impI)
      fix \<beta>'
      assume "Inl \<beta>' \<in> ftv ?B0"
      then have "\<beta>' \<notin> clos_vars H ?F" by (rule noQ)
      then show "fst (qsubst (clos_vars H ?F) k) \<beta>' = fst id_subst \<beta>'"
        by (simp add: qsubst_def id_subst_def)
    next
      fix r
      assume "Inr r \<in> ftv ?B0"
      show "snd (qsubst (clos_vars H ?F) k) r = snd id_subst r" by (simp add: id_subst_def)
    qed
    then show ?thesis using tsubst_cong[of _ id_subst ?B0] by simp
  qed
  have var_cl: "B = ?B0" if Vy: "closure H ?F \<triangleright> Var f : B" for B
  proof -
    obtain k Ty where "\<forall>i. valid_ty (k i)" and Ty: "elookup H f = Some Ty"
      and B: "B = tsubst (qsubst (clos_vars H ?F) k) Ty"
      by (rule closure_Var_inv[OF Vy])
    have "Ty = ?B0" using Ty lk[of f] by simp
    with B idle show ?thesis by simp
  qed
  from P obtain B where F1: "closure H ?F \<triangleright> Var f : B \<rightarrow> T" and F2: "closure H ?F \<triangleright> Var f : B"
    by (auto elim: sdtyping_AppE)
  have "B \<rightarrow> T = ?B0" using var_cl[OF F1] .
  moreover have "B = ?B0" using var_cl[OF F2] .
  ultimately have "?B0 \<rightarrow> T = ?B0" by simp
  then show False using fun_neq_self by blast
qed

lemma shared_not_separated: "\<not> separated (eps_shared f g z \<delta> \<rho>)"
proof
  have neq: "f \<noteq> g" "f \<noteq> z" "g \<noteq> z" using vars by auto
  let ?m = "fmupd z (SVar \<delta>) (fmupd f (SFun (SBnd 0) (SBnd 0)) (fmupd g (SFun (SBnd 0) (SBnd 0)) fmempty))"
  assume "separated (eps_shared f g z \<delta> \<rho>)"
  then have S: "\<forall>x y \<sigma> \<tau>. fmlookup ?m x = Some \<sigma> \<longrightarrow> fmlookup ?m y = Some \<tau> \<longrightarrow> x \<noteq> y \<longrightarrow>
      sbnd \<sigma> \<inter> sbnd \<tau> = {}"
    by (simp only: eps_shared_def separated.simps)
  have "fmlookup ?m f = Some (SFun (SBnd 0) (SBnd 0))" and "fmlookup ?m g = Some (SFun (SBnd 0) (SBnd 0))"
    using neq by simp_all
  with S neq have "sbnd (SFun (SBnd 0) (SBnd 0)) \<inter> sbnd (SFun (SBnd 0) (SBnd 0)) = {}" by blast
  then show False by simp
qed

lemma shared_dist_typing_reduct:
  "dist (eps_shared f g z \<delta> \<rho>) \<turnstile> Comp (App (Var f) (Var f)) (Extn (Var g) z Id) :
     ug (smono (TVar \<gamma> \<rightarrow> TVar \<gamma>))"
  using Theorem_2[OF red.Beta2 Lemma_4[OF shared_typing]] .

lemma shared_collect_dist_typing_reduct:
  "qcollect (dist (eps_shared f g z \<delta> \<rho>)) \<triangleright> Comp (App (Var f) (Var f)) (Extn (Var g) z Id) :
     TVar \<gamma> \<rightarrow> TVar \<gamma>"
  using shared_dist_typing_reduct gen_inst_refl by (rule Lemma_6)

theorem Lemma_7_fails_unseparated:
  "App (Lam z (App (Var f) (Var f))) (Var g) \<rightarrow>\<^sub>e\<^sub>n\<^sub>v Comp (App (Var f) (Var f)) (Extn (Var g) z Id) \<and>
   eps_shared f g z \<delta> \<rho> \<triangleright> App (Lam z (App (Var f) (Var f))) (Var g) : TVar \<gamma> \<rightarrow> TVar \<gamma> \<and>
   \<not> eps_shared f g z \<delta> \<rho> \<triangleright> Comp (App (Var f) (Var f)) (Extn (Var g) z Id) : TVar \<gamma> \<rightarrow> TVar \<gamma>"
  using red.Beta2 shared_typing shared_reduct_untypable by blast

end

text \<open>An instance: the separation hypothesis of \<open>Lemma_7_sep\<close> cannot be dropped.\<close>

corollary Lemma_7_sep_hyp_needed:
  "\<not> (\<forall>M M' \<epsilon> A. M \<rightarrow>\<^sub>e\<^sub>n\<^sub>v M' \<longrightarrow> \<epsilon> \<triangleright> M : A \<longrightarrow> \<epsilon> \<triangleright> M' : A)"
proof -
  have d: "distinct [0::nat, 1, 2]" by simp
  have p: "{|0::nat, 1, 2|} |\<subseteq>| pvar (EVar {|0, 1, 2|} 0)" by simp
  from Lemma_7_fails_unseparated[OF d p, of 0 0] show ?thesis by blast
qed

subsection \<open>Note G21: Lemma 4 fails for the printed closure\<close>

text \<open>Formalization of the counterexample of note G21.  The printed closure quantifies every
  type variable of \<open>H\<close> that is not avoided, also one that occurs in the types of two
  bindings.  \<open>\<epsilon> \<triangleright>\<^sub>p M : A\<close> is the syntax-directed type system with the printed closure in rule
  Comp; its other rules are those of \<open>\<triangleright>\<close>.  For \<open>N\<^sub>0 = (\<lambda>w.((w/f)\<cdot>((w/g)\<cdot>id)))(\<lambda>u.u)\<close> and
  \<open>M\<^sub>0 = (f g) \<circ> N\<^sub>0\<close>, \<open>\<epsilon>\<^sub>0 \<triangleright>\<^sub>p M\<^sub>0 : \<beta> \<rightarrow> \<beta>\<close> for \<open>\<epsilon>\<^sub>0 = {w : \<delta>\<^sub>1}{u : \<delta>\<^sub>2}{f : \<delta>\<^sub>3}{g : \<delta>\<^sub>4}\<rho>\<close>
  (\<open>G21_printed_typing\<close>), but \<open>M\<^sub>0\<close> has no \<open>\<turnstile>\<close>-type under any context (\<open>G21_M0_untypable\<close>),
  in particular not under \<open>dist(\<epsilon>\<^sub>0)\<close>.  So Lemma 4 does not hold for \<open>\<triangleright>\<^sub>p\<close>.\<close>

definition closure_printed :: "envty \<Rightarrow> tvar set \<Rightarrow> senv" where
  "closure_printed H F =
     sclose_map_env (\<lambda>\<alpha>. if \<alpha> \<notin> F \<and> Inl \<alpha> \<in> ftv_env H then Some \<alpha> else None) (smono_env H)"

inductive sdtyping_printed :: "senv \<Rightarrow> trm \<Rightarrow> ty \<Rightarrow> bool"  ("_ \<triangleright>\<^sub>p _ : _" [51, 51, 51] 50) where
  Var: "fmlookup m x = Some \<sigma> \<Longrightarrow> valid_senv (SE m \<rho>) \<Longrightarrow> \<forall>i. valid_ty (f i) \<Longrightarrow>
    SE m \<rho> \<triangleright>\<^sub>p Var x : sinst f \<sigma>"
| Lam: "SE (fmupd x (smono A) m) \<rho> \<triangleright>\<^sub>p M : B \<Longrightarrow> valid_sty c \<Longrightarrow>
    SE (fmupd x c m) \<rho> \<triangleright>\<^sub>p Lam x M : A \<rightarrow> B"
| App: "\<epsilon> \<triangleright>\<^sub>p M : A \<rightarrow> B \<Longrightarrow> \<epsilon> \<triangleright>\<^sub>p N : A \<Longrightarrow> \<epsilon> \<triangleright>\<^sub>p App M N : B"
| Id: "valid_senv \<epsilon> \<Longrightarrow> \<forall>i. valid_ty (f i) \<Longrightarrow> \<epsilon> \<triangleright>\<^sub>p Id : TEnv (sinst_env f \<epsilon>)"
| Comp: "\<epsilon> \<triangleright>\<^sub>p N : TEnv H \<Longrightarrow> closure_printed H (Ftv_env \<epsilon>) \<triangleright>\<^sub>p M : A \<Longrightarrow> \<epsilon> \<triangleright>\<^sub>p Comp M N : A"
| Extn: "\<epsilon> \<triangleright>\<^sub>p M : A \<Longrightarrow> \<epsilon> \<triangleright>\<^sub>p N : TEnv (\<lbrace>x : C\<rbrace> H) \<Longrightarrow> x |\<notin>| edom H \<Longrightarrow>
    \<epsilon> \<triangleright>\<^sub>p Extn M x N : TEnv (\<lbrace>x : A\<rbrace> H)"

lemma closure_printed_SE:
  "closure_printed H F =
     SE (fmmap (\<lambda>T. sclose_map (\<lambda>\<alpha>. if \<alpha> \<notin> F \<and> Inl \<alpha> \<in> ftv_env H then Some \<alpha> else None) (smono T))
       (ebinds H)) (erow H)"
  by (cases H) (simp add: closure_printed_def fmap.map_comp o_def)

lemma valid_closure_printed [simp]: "valid_senv (closure_printed H F) \<longleftrightarrow> valid_env H"
  by (simp add: closure_printed_def)

lemma sdtyping_printed_valid: "\<epsilon> \<triangleright>\<^sub>p M : A \<Longrightarrow> valid_senv \<epsilon> \<and> valid_ty A"
proof (induction rule: sdtyping_printed.induct)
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

lemma sdp_Var':
  "fmlookup m x = Some \<sigma> \<Longrightarrow> valid_senv (SE m \<rho>) \<Longrightarrow> \<forall>i. valid_ty (h i) \<Longrightarrow> T = sinst h \<sigma> \<Longrightarrow>
    SE m \<rho> \<triangleright>\<^sub>p Var x : T"
  using sdtyping_printed.Var by blast

lemma sdp_Id':
  "valid_senv \<epsilon> \<Longrightarrow> \<forall>i. valid_ty (h i) \<Longrightarrow> E = sinst_env h \<epsilon> \<Longrightarrow> \<epsilon> \<triangleright>\<^sub>p Id : TEnv E"
  using sdtyping_printed.Id by blast

lemma sdp_Extn':
  "\<epsilon> \<triangleright>\<^sub>p M : A \<Longrightarrow> \<epsilon> \<triangleright>\<^sub>p N : TEnv E \<Longrightarrow> E = \<lbrace>x : C\<rbrace> H \<Longrightarrow> x |\<notin>| edom H \<Longrightarrow>
    E' = \<lbrace>x : A\<rbrace> H \<Longrightarrow> \<epsilon> \<triangleright>\<^sub>p Extn M x N : TEnv E'"
  using sdtyping_printed.Extn by blast

text \<open>\<open>M\<^sub>0\<close> is not typable in \<open>\<turnstile>\<close>: by Lemma 6 it would be typable in \<open>\<triangleright>\<close> under \<open>collect(\<Gamma>)\<close>.
  There \<open>N\<^sub>0\<close> binds \<open>f\<close>, \<open>g\<close> and \<open>w\<close> to the type \<open>A\<close> of \<open>\<lambda>u.u\<close>, so the closure quantifies no type
  variable of \<open>A\<close>, and \<open>f g\<close> would need \<open>A = A \<rightarrow> T\<close>.\<close>

theorem G21_M0_untypable:
  assumes fg: "f \<noteq> g" and wf: "w \<noteq> f" and wg: "w \<noteq> g"
  shows "\<not> \<Gamma> \<turnstile> Comp (App (Var f) (Var g))
      (App (Lam w (Extn (Var w) f (Extn (Var w) g Id))) (Lam u (Var u))) : \<A>"
proof
  let ?N0 = "App (Lam w (Extn (Var w) f (Extn (Var w) g Id))) (Lam u (Var u))"
  have fw: "f \<noteq> w" and gw: "g \<noteq> w" using wf wg by auto
  assume M0: "\<Gamma> \<turnstile> Comp (App (Var f) (Var g)) ?N0 : \<A>"
  obtain T where T: "T \<in> uinsts \<A>" using uinsts_nonempty by blast
  from M0 T have "qcollect \<Gamma> \<triangleright> Comp (App (Var f) (Var g)) ?N0 : T" by (rule Lemma_6_inst)
  then obtain H where N0: "qcollect \<Gamma> \<triangleright> ?N0 : TEnv H"
    and P: "closure H (Ftv_env (qcollect \<Gamma>)) \<triangleright> App (Var f) (Var g) : T"
    by (auto elim: sdtyping_CompE)
  from N0 obtain A where "qcollect \<Gamma> \<triangleright> Lam w (Extn (Var w) f (Extn (Var w) g Id)) : A \<rightarrow> TEnv H"
    by (auto elim: sdtyping_AppE)
  then obtain m \<rho> where ctx: "SE (fmupd w (smono A) m) \<rho> \<triangleright> Extn (Var w) f (Extn (Var w) g Id) : TEnv H"
    by (auto elim: sdtyping_LamE)
  let ?c = "SE (fmupd w (smono A) m) \<rho>"
  have lkw: "fmlookup (fmupd w (smono A) m) w = Some (smono A)" by simp
  have varw: "B = A" if Vw: "?c \<triangleright> Var w : B" for B
  proof -
    obtain h where "\<forall>i. valid_ty (h i)" and "B = sinst h (smono A)"
      by (rule sdtyping_Var_inst[OF Vw lkw])
    then show ?thesis by simp
  qed
  from ctx obtain A3 C3 H3 where H: "H = \<lbrace>f : A3\<rbrace> H3" and w3: "?c \<triangleright> Var w : A3"
    and inner: "?c \<triangleright> Extn (Var w) g Id : TEnv (\<lbrace>f : C3\<rbrace> H3)"
    by (auto elim: sdtyping_ExtnE)
  from inner obtain A4 C4 H4 where H3eq: "\<lbrace>f : C3\<rbrace> H3 = \<lbrace>g : A4\<rbrace> H4" and w4: "?c \<triangleright> Var w : A4"
    and idt: "?c \<triangleright> Id : TEnv (\<lbrace>g : C4\<rbrace> H4)"
    by (auto elim: sdtyping_ExtnE)
  from idt obtain h where "\<lbrace>g : C4\<rbrace> H4 = sinst_env h ?c"
    by (auto elim: sdtyping_IdE)
  then have "elookup (\<lbrace>g : C4\<rbrace> H4) w = elookup (sinst_env h ?c) w" by simp
  then have H4w: "elookup H4 w = Some A" using gw by simp
  have A3: "A3 = A" using varw[OF w3] .
  have A4: "A4 = A" using varw[OF w4] .
  have Hf: "elookup H f = Some A" using H A3 by simp
  have Hg: "elookup H g = Some A"
  proof -
    have "elookup (\<lbrace>f : C3\<rbrace> H3) g = elookup (\<lbrace>g : A4\<rbrace> H4) g" using H3eq by simp
    then have "elookup H3 g = Some A" using fg A4 by simp
    then show ?thesis using H fg by simp
  qed
  let ?F = "Ftv_env (qcollect \<Gamma>)"
  have noQ: "\<beta> \<notin> clos_vars H ?F" if \<beta>A: "Inl \<beta> \<in> ftv A" for \<beta>
  proof
    assume "\<beta> \<in> clos_vars H ?F"
    then have "\<exists>!z. \<exists>B. elookup H z = Some B \<and> Inl \<beta> \<in> ftv B" by (simp add: clos_vars_def)
    then obtain z where uniq: "\<And>y. (\<exists>B. elookup H y = Some B \<and> Inl \<beta> \<in> ftv B) \<Longrightarrow> y = z"
      by (elim ex1E) blast
    have "f = z" by (rule uniq) (use Hf \<beta>A in blast)
    moreover have "g = z" by (rule uniq) (use Hg \<beta>A in blast)
    ultimately show False using fg by simp
  qed
  have idleA: "tsubst (qsubst (clos_vars H ?F) h) A = A" for h
  proof -
    have "sagree (qsubst (clos_vars H ?F) h) id_subst (ftv A)"
      unfolding sagree_def
    proof (intro conjI allI impI)
      fix \<beta>
      assume "Inl \<beta> \<in> ftv A"
      then have "\<beta> \<notin> clos_vars H ?F" by (rule noQ)
      then show "fst (qsubst (clos_vars H ?F) h) \<beta> = fst id_subst \<beta>"
        by (simp add: qsubst_def id_subst_def)
    next
      fix r
      assume "Inr r \<in> ftv A"
      show "snd (qsubst (clos_vars H ?F) h) r = snd id_subst r" by (simp add: id_subst_def)
    qed
    then show ?thesis using tsubst_cong[of _ id_subst A] by simp
  qed
  have var_cl: "B = A" if Vy: "closure H ?F \<triangleright> Var y : B" and Hy: "elookup H y = Some A" for y B
  proof -
    obtain h Ty where "\<forall>i. valid_ty (h i)" and "elookup H y = Some Ty"
      and "B = tsubst (qsubst (clos_vars H ?F) h) Ty"
      by (rule closure_Var_inv[OF Vy])
    with Hy idleA show ?thesis by simp
  qed
  from P obtain B where F1: "closure H ?F \<triangleright> Var f : B \<rightarrow> T" and F2: "closure H ?F \<triangleright> Var g : B"
    by (auto elim: sdtyping_AppE)
  have "B \<rightarrow> T = A" using var_cl[OF F1 Hf] .
  moreover have "B = A" using var_cl[OF F2 Hg] .
  ultimately have "A \<rightarrow> T = A" by simp
  with fun_neq_self show False by blast
qed

context
  fixes w u f g :: var and \<rho> :: evar and \<delta>\<^sub>1 \<delta>\<^sub>2 \<delta>\<^sub>3 \<delta>\<^sub>4 \<alpha> \<beta> :: tvar
  assumes vars: "distinct [w, u, f, g]" and pv: "{|w, u, f, g|} |\<subseteq>| pvar \<rho>"
    and \<alpha>\<delta>: "\<alpha> \<notin> {\<delta>\<^sub>1, \<delta>\<^sub>2, \<delta>\<^sub>3, \<delta>\<^sub>4}"
begin

lemma G21_printed_typing:
  "SE (fmupd w (SVar \<delta>\<^sub>1) (fmupd u (SVar \<delta>\<^sub>2) (fmupd f (SVar \<delta>\<^sub>3) (fmupd g (SVar \<delta>\<^sub>4) fmempty)))) \<rho> \<triangleright>\<^sub>p
     Comp (App (Var f) (Var g)) (App (Lam w (Extn (Var w) f (Extn (Var w) g Id))) (Lam u (Var u))) :
     TVar \<beta> \<rightarrow> TVar \<beta>"
proof -
  have neq: "w \<noteq> u" "w \<noteq> f" "w \<noteq> g" "u \<noteq> f" "u \<noteq> g" "f \<noteq> g"
    "u \<noteq> w" "f \<noteq> w" "g \<noteq> w" "f \<noteq> u" "g \<noteq> u" "g \<noteq> f"
    using vars by auto
  have pvs: "w |\<in>| pvar \<rho>" "u |\<in>| pvar \<rho>" "f |\<in>| pvar \<rho>" "g |\<in>| pvar \<rho>"
    using pv by auto
  let ?m = "fmupd u (SVar \<delta>\<^sub>2) (fmupd f (SVar \<delta>\<^sub>3) (fmupd g (SVar \<delta>\<^sub>4) fmempty))"
  let ?\<epsilon>0 = "SE (fmupd w (SVar \<delta>\<^sub>1) ?m) \<rho>"
  let ?A = "TVar \<alpha> \<rightarrow> TVar \<alpha>"
  let ?c = "SE (fmupd w (smono ?A) ?m) \<rho>"
  let ?H1 = "\<lbrace>w : ?A\<rbrace> \<lbrace>u : TVar \<delta>\<^sub>2\<rbrace> \<lbrace>f : TVar \<delta>\<^sub>3\<rbrace> Env fmempty \<rho>"
  let ?H2 = "\<lbrace>g : ?A\<rbrace> \<lbrace>w : ?A\<rbrace> \<lbrace>u : TVar \<delta>\<^sub>2\<rbrace> Env fmempty \<rho>"
  let ?H0 = "\<lbrace>f : ?A\<rbrace> ?H2"
  have vc: "valid_senv ?c" using pvs by auto
  have wA: "?c \<triangleright>\<^sub>p Var w : ?A"
    using vc by (intro sdp_Var'[where h = TVar and \<sigma> = "smono ?A"]) simp_all
  have idt: "?c \<triangleright>\<^sub>p Id : TEnv (\<lbrace>g : TVar \<delta>\<^sub>4\<rbrace> ?H1)"
  proof (rule sdp_Id'[where h = TVar])
    show "\<lbrace>g : TVar \<delta>\<^sub>4\<rbrace> ?H1 = sinst_env TVar ?c"
      by (rule env_eqI) (use neq in auto)
  qed (use vc in simp_all)
  have ext_g: "?c \<triangleright>\<^sub>p Extn (Var w) g Id : TEnv (\<lbrace>g : ?A\<rbrace> ?H1)"
    by (rule sdp_Extn'[OF wA idt refl]) (use neq in simp_all)
  have ext_f: "?c \<triangleright>\<^sub>p Extn (Var w) f (Extn (Var w) g Id) : TEnv ?H0"
  proof (rule sdp_Extn'[OF wA ext_g, where C = "TVar \<delta>\<^sub>3" and H = ?H2])
    show "\<lbrace>g : ?A\<rbrace> ?H1 = \<lbrace>f : TVar \<delta>\<^sub>3\<rbrace> ?H2" by (rule env_eqI) (use neq in auto)
    show "f |\<notin>| edom ?H2" using neq by simp
  qed simp
  have lam_w: "?\<epsilon>0 \<triangleright>\<^sub>p Lam w (Extn (Var w) f (Extn (Var w) g Id)) : ?A \<rightarrow> TEnv ?H0"
    using ext_f by (rule sdtyping_printed.Lam) simp
  have lam_u: "?\<epsilon>0 \<triangleright>\<^sub>p Lam u (Var u) : ?A"
  proof -
    let ?mu = "fmupd w (SVar \<delta>\<^sub>1) (fmupd f (SVar \<delta>\<^sub>3) (fmupd g (SVar \<delta>\<^sub>4) fmempty))"
    have eq: "fmupd w (SVar \<delta>\<^sub>1) ?m = fmupd u (SVar \<delta>\<^sub>2) ?mu"
      using neq by (simp add: fmupd_reorder_neq)
    have vu: "valid_senv (SE (fmupd u (smono (TVar \<alpha>)) ?mu) \<rho>)"
      using pvs by auto
    have "SE (fmupd u (smono (TVar \<alpha>)) ?mu) \<rho> \<triangleright>\<^sub>p Var u : TVar \<alpha>"
      using vu by (intro sdp_Var'[where h = TVar and \<sigma> = "smono (TVar \<alpha>)"]) simp_all
    then have "SE (fmupd u (SVar \<delta>\<^sub>2) ?mu) \<rho> \<triangleright>\<^sub>p Lam u (Var u) : TVar \<alpha> \<rightarrow> TVar \<alpha>"
      by (rule sdtyping_printed.Lam) simp
    then show ?thesis by (simp only: eq)
  qed
  have N0: "?\<epsilon>0 \<triangleright>\<^sub>p App (Lam w (Extn (Var w) f (Extn (Var w) g Id))) (Lam u (Var u)) : TEnv ?H0"
    using lam_w lam_u by (rule sdtyping_printed.App)
  let ?F = "Ftv_env ?\<epsilon>0"
  let ?g = "\<lambda>\<gamma>. if \<gamma> \<notin> ?F \<and> Inl \<gamma> \<in> ftv_env ?H0 then Some \<gamma> else None"
  have \<alpha>F: "\<alpha> \<notin> ?F"
  proof
    assume "\<alpha> \<in> ?F"
    then obtain x s where xs: "fmlookup (fmupd w (SVar \<delta>\<^sub>1) ?m) x = Some s" and \<alpha>s: "\<alpha> \<in> Ftv s"
      using Ftv_env_iff by blast
    from xs have "s \<in> {SVar \<delta>\<^sub>1, SVar \<delta>\<^sub>2, SVar \<delta>\<^sub>3, SVar \<delta>\<^sub>4}" by (auto split: if_splits)
    with \<alpha>s \<alpha>\<delta> show False by auto
  qed
  have g\<alpha>: "?g \<alpha> = Some \<alpha>"
  proof -
    let ?h0 = "fmupd f ?A (fmupd g ?A (fmupd w ?A (fmupd u (TVar \<delta>\<^sub>2) fmempty)))"
    have "fmlookup ?h0 f = Some ?A" by simp
    then have "?A \<in> fmran' ?h0" by (rule fmran'I)
    then have "ftv ?A \<subseteq> ftv_env (Env ?h0 \<rho>)" by (rule ftv_sub_ftv_env)
    then have "Inl \<alpha> \<in> ftv_env ?H0" by simp
    with \<alpha>F have "\<alpha> \<notin> ?F \<and> Inl \<alpha> \<in> ftv_env ?H0" by blast
    then show ?thesis by (rule if_P)
  qed
  have cl: "closure_printed ?H0 ?F = SE (fmmap (\<lambda>T. sclose_map ?g (smono T)) (ebinds ?H0)) (erow ?H0)"
    by (rule closure_printed_SE)
  have "valid_ty (TEnv ?H0)" using sdtyping_printed_valid[OF N0] by (rule conjunct2)
  then have vH0: "valid_env ?H0" by (simp only: valid_ty.simps)
  have vcl: "valid_senv (SE (fmmap (\<lambda>T. sclose_map ?g (smono T)) (ebinds ?H0)) (erow ?H0))"
    using vH0 by (simp only: cl[symmetric] valid_closure_printed)
  define \<sigma>A where "\<sigma>A = sclose_map ?g (smono ?A)"
  have inst: "sinst h \<sigma>A = h \<alpha> \<rightarrow> h \<alpha>" for h
    using g\<alpha> by (simp add: \<sigma>A_def)
  have Vf: "closure_printed ?H0 ?F \<triangleright>\<^sub>p Var f : (TVar \<beta> \<rightarrow> TVar \<beta>) \<rightarrow> (TVar \<beta> \<rightarrow> TVar \<beta>)"
  proof -
    let ?h = "\<lambda>i. if i = \<alpha> then TVar \<beta> \<rightarrow> TVar \<beta> else TVar i"
    have "fmlookup (fmmap (\<lambda>T. sclose_map ?g (smono T)) (ebinds ?H0)) f = Some \<sigma>A"
      by (simp add: \<sigma>A_def)
    then have "SE (fmmap (\<lambda>T. sclose_map ?g (smono T)) (ebinds ?H0)) (erow ?H0) \<triangleright>\<^sub>p Var f :
        (TVar \<beta> \<rightarrow> TVar \<beta>) \<rightarrow> (TVar \<beta> \<rightarrow> TVar \<beta>)"
      using vcl by (rule sdp_Var'[where h = ?h]) (simp_all add: inst)
    then show ?thesis by (simp only: cl)
  qed
  have Vg: "closure_printed ?H0 ?F \<triangleright>\<^sub>p Var g : TVar \<beta> \<rightarrow> TVar \<beta>"
  proof -
    let ?h = "\<lambda>i. if i = \<alpha> then TVar \<beta> else TVar i"
    have "fmlookup (fmmap (\<lambda>T. sclose_map ?g (smono T)) (ebinds ?H0)) g = Some \<sigma>A"
      using neq by (simp add: \<sigma>A_def)
    then have "SE (fmmap (\<lambda>T. sclose_map ?g (smono T)) (ebinds ?H0)) (erow ?H0) \<triangleright>\<^sub>p Var g :
        TVar \<beta> \<rightarrow> TVar \<beta>"
      using vcl by (rule sdp_Var'[where h = ?h]) (simp_all add: inst)
    then show ?thesis by (simp only: cl)
  qed
  have ff: "closure_printed ?H0 ?F \<triangleright>\<^sub>p App (Var f) (Var g) : TVar \<beta> \<rightarrow> TVar \<beta>"
    using Vf Vg by (rule sdtyping_printed.App)
  show ?thesis using N0 ff by (rule sdtyping_printed.Comp)
qed

theorem G21_Lemma_4_fails:
  "SE (fmupd w (SVar \<delta>\<^sub>1) (fmupd u (SVar \<delta>\<^sub>2) (fmupd f (SVar \<delta>\<^sub>3) (fmupd g (SVar \<delta>\<^sub>4) fmempty)))) \<rho> \<triangleright>\<^sub>p
     Comp (App (Var f) (Var g)) (App (Lam w (Extn (Var w) f (Extn (Var w) g Id))) (Lam u (Var u))) :
     TVar \<beta> \<rightarrow> TVar \<beta> \<and>
   \<not> dist (SE (fmupd w (SVar \<delta>\<^sub>1) (fmupd u (SVar \<delta>\<^sub>2) (fmupd f (SVar \<delta>\<^sub>3) (fmupd g (SVar \<delta>\<^sub>4) fmempty)))) \<rho>)
     \<turnstile> Comp (App (Var f) (Var g)) (App (Lam w (Extn (Var w) f (Extn (Var w) g Id))) (Lam u (Var u))) :
     ug (smono (TVar \<beta> \<rightarrow> TVar \<beta>))"
proof
  show "SE (fmupd w (SVar \<delta>\<^sub>1) (fmupd u (SVar \<delta>\<^sub>2) (fmupd f (SVar \<delta>\<^sub>3) (fmupd g (SVar \<delta>\<^sub>4) fmempty)))) \<rho> \<triangleright>\<^sub>p
     Comp (App (Var f) (Var g)) (App (Lam w (Extn (Var w) f (Extn (Var w) g Id))) (Lam u (Var u))) :
     TVar \<beta> \<rightarrow> TVar \<beta>"
    by (rule G21_printed_typing)
  have "f \<noteq> g" "w \<noteq> f" "w \<noteq> g" using vars by auto
  then show "\<not> dist (SE (fmupd w (SVar \<delta>\<^sub>1) (fmupd u (SVar \<delta>\<^sub>2) (fmupd f (SVar \<delta>\<^sub>3) (fmupd g (SVar \<delta>\<^sub>4) fmempty)))) \<rho>)
     \<turnstile> Comp (App (Var f) (Var g)) (App (Lam w (Extn (Var w) f (Extn (Var w) g Id))) (Lam u (Var u))) :
     ug (smono (TVar \<beta> \<rightarrow> TVar \<beta>))"
    by (rule G21_M0_untypable)
qed

end

end
