theory Subject_Reduction
  imports Syntax_Directed Untyped
begin

section \<open>The subject reduction theorems (Section 4.2, part 2) and the reductions of Section 3.3\<close>

text \<open>
  Lemma 7 and Theorem 2 of \<^verbatim>\<open>md/4-2-revised2.md\<close> (notes H14 and H15, and notes G26 and G27
  of part 1), and the two claims about reductions in \<^verbatim>\<open>md/3-3-revised2.md\<close> (as in part 1): a
  reduction by rule VarRef, and a term that is not typable but reduces to a typable term, so
  that subject expansion fails.

  As in part 1, Lemma 7 is proved by induction on the reduction for every
  outermost-quantified environment type \<open>\<epsilon>\<close> that is separated: every bound variable of either
  kind occurs in one place, that is, the bindings have disjoint sets of bound variables and a
  quantified tail does not occur in the bindings (note H14).  The contexts \<open>collect(\<Gamma>)\<close> of the
  lemma and the closures are separated, and so are the contexts of the premises of both forms of
  rule Lam when the context of the conclusion is separated; so the induction hypothesis applies
  in the contextual cases.  The cases of the
  rules are proved in \<open>\<triangleright>\<close> itself, with Lemmas 3 and 8 and the renaming of the variables
  quantified by a closure to fresh ones (\<open>closure_ren_le\<close>), instead of the detour through
  \<open>\<turnstile>\<close> of the paper.  In rule Beta1 with the second form of rule Lam, Lemma 8 with a
  substitution of the quantified tail makes the binding of the variable explicit (note H14).
  Rule Beta2 uses an instance of \<open>\<epsilon>\<close> with fresh variables, each of which is in one place; this
  is where the separation of \<open>\<epsilon>\<close> is used.  The separation cannot be dropped: for some type
  whose bindings share a bound variable, the lemma fails (\<open>Lemma_7_sep_hyp_needed\<close>).
\<close>

subsection \<open>Inversion of the syntax-directed rules\<close>

inductive_cases sdtyping_VarE: "\<epsilon> \<triangleright> Var x : A"
inductive_cases sdtyping_LamE: "\<epsilon> \<triangleright> Lam x M : A"
inductive_cases sdtyping_AppE: "\<epsilon> \<triangleright> App M N : A"
inductive_cases sdtyping_IdE: "\<epsilon> \<triangleright> Id : A"
inductive_cases sdtyping_CompE: "\<epsilon> \<triangleright> Comp M N : A"
inductive_cases sdtyping_ExtnE: "\<epsilon> \<triangleright> Extn M x N : A"

subsection \<open>Facts about the closure\<close>

text \<open>An instantiation restricted to the variables quantified by a closure (a type
  substitution, \<open>valid_subst_srestrict_inst\<close>) does not touch a type whose free variables the
  closure avoids.\<close>

lemma closure_subst_idle: "ssubst_env (srestrict \<phi> (clos_vars H (Ftv_env e))) e = e"
  by (rule ssubst_env_idle) (auto simp: sdom_srestrict clos_vars_def)

lemma ssubst_env_ren_idle:
  assumes "\<forall>v. v \<notin> Q \<longrightarrow> vimg \<theta> v = var_ty v" and "Q \<inter> Ftv_env e = {}"
  shows "ssubst_env \<theta> e = e"
  using assms by (intro ssubst_env_idle) (auto simp: in_sdom_vimg)

lemma srestrict_id_subst [simp]: "srestrict id_subst S = id_subst"
  by (simp add: srestrict_def id_subst_def fun_eq_iff)

text \<open>A binding of \<open>H\<close> can be used with the type it has in \<open>H\<close> under the closure of \<open>H\<close>.\<close>

lemma Var_closure:
  assumes H: "valid_env H" and y: "elookup H y = Some A"
  shows "closure H F \<triangleright> Var y : A"
proof (rule sdtyping.Var)
  show "valid_senv (closure H F)" using H by simp
  show "tail_only (closure H F)" by (rule tail_only_closure)
  show "valid_inst id_subst" by simp
  show "elookup (sinst_env id_subst (closure H F)) y = Some A"
    using y by (simp add: sinst_env_closure)
qed

lemma closure_Var_inv:
  assumes "closure H F \<triangleright> Var y : T"
  obtains \<phi> where "valid_inst \<phi>" and "elookup (esubst (srestrict \<phi> (clos_vars H F)) H) y = Some T"
  using assms by (auto elim: sdtyping_VarE simp: sinst_env_closure)

text \<open>An instance of \<open>\<epsilon>\<close> is \<open>\<epsilon>\<close> itself in the closure of the instance: \<open>\<epsilon>\<close> is at least as
  general (case IdR).\<close>

lemma closure_Id_le:
  assumes \<phi>: "valid_inst \<phi>"
  shows "\<epsilon> \<preceq>\<^sub>e closure (sinst_env \<phi> \<epsilon>) (Ftv_env \<epsilon>)"
  unfolding gen_inst_env_iff
proof
  fix E
  assume "E \<in> sinsts_env (closure (sinst_env \<phi> \<epsilon>) (Ftv_env \<epsilon>))"
  then obtain \<psi> where \<psi>: "valid_inst \<psi>" and E: "E = sinst_env \<psi> (closure (sinst_env \<phi> \<epsilon>) (Ftv_env \<epsilon>))"
    unfolding sinsts_env_def by blast
  let ?\<theta> = "srestrict \<psi> (clos_vars (sinst_env \<phi> \<epsilon>) (Ftv_env \<epsilon>))"
  have \<theta>: "valid_subst ?\<theta>" using \<psi> by (rule valid_subst_srestrict_inst) simp
  have "E = esubst ?\<theta> (sinst_env \<phi> \<epsilon>)" using E by (simp add: sinst_env_closure)
  also have "\<dots> = sinst_env (\<phi> \<circ>\<^sub>s ?\<theta>) (ssubst_env ?\<theta> \<epsilon>)" by (rule sinst_env_ssubst[symmetric])
  also have "ssubst_env ?\<theta> \<epsilon> = \<epsilon>" by (rule closure_subst_idle)
  finally have "E = sinst_env (\<phi> \<circ>\<^sub>s ?\<theta>) \<epsilon>" .
  moreover have "valid_inst (\<phi> \<circ>\<^sub>s ?\<theta>)" using \<phi> \<theta> by (rule valid_inst_scomp)
  ultimately show "E \<in> sinsts_env \<epsilon>" unfolding sinsts_env_def by blast
qed

text \<open>The renaming lemma \<open>closure_ren_le\<close> for the identity substitution: the variables of both
  kinds quantified by the closure are renamed to fresh ones, and the new closure may avoid
  another finite set \<open>F'\<close>.\<close>

lemma closure_rename:
  assumes H: "valid_env H" and F': "finite F'"
  obtains \<theta> where "valid_subst \<theta>" and "\<forall>v. v \<notin> clos_vars H F \<longrightarrow> vimg \<theta> v = var_ty v"
    and "closure (esubst \<theta> H) F' \<preceq>\<^sub>e closure H F"
proof -
  obtain \<theta> where v: "valid_subst \<theta>" and ag: "\<forall>v. v \<notin> clos_vars H F \<longrightarrow> vimg \<theta> v = vimg id_subst v"
    and le: "closure (esubst \<theta> H) F' \<preceq>\<^sub>e ssubst_env id_subst (closure H F)"
    by (rule closure_ren_le[OF valid_id_subst H F'])
  have ag': "\<forall>v. v \<notin> clos_vars H F \<longrightarrow> vimg \<theta> v = var_ty v" using ag by simp
  have le': "closure (esubst \<theta> H) F' \<preceq>\<^sub>e closure H F" using le by simp
  show ?thesis using v ag' le' by (rule that)
qed

text \<open>Case Beta1, the first form of rule Lam: the scheme of the premise, with \<open>{x : A}\<close> in
  place of the binding of \<open>x\<close> in a closure, is less general than the closure of the
  environment monotype with the binding \<open>{x : A}\<close>, if the free variables of \<open>A\<close> are avoided by
  the closure.  A variable quantified by the closure of \<open>H\<close> that is in another place than the
  binding of \<open>x\<close> is still in one place, and it is not in \<open>A\<close>.\<close>

lemma clos_vars_upd:
  assumes vQ: "v \<in> clos_vars H F" and AF: "ftv A \<subseteq> F"
    and place: "v = Inr (erow H) \<or> (\<exists>y T. y \<noteq> x \<and> elookup H y = Some T \<and> v \<in> ftv T)"
  shows "v \<in> clos_vars (Env (fmupd x A (ebinds H)) (erow H)) F"
proof -
  let ?HA = "Env (fmupd x A (ebinds H)) (erow H)"
  have vF: "v \<notin> F" and op: "one_place H v" using vQ by (simp_all add: clos_vars_def)
  have vA: "v \<notin> ftv A" using vF AF by blast
  have "one_place ?HA v"
  proof (cases "v = Inr (erow H)")
    case True
    have "v \<notin> ftv B" if "elookup ?HA z = Some B" for z B
    proof (cases "z = x")
      case True
      with that vA show ?thesis by simp
    next
      case False
      with that have "elookup H z = Some B" by simp
      with op \<open>v = Inr (erow H)\<close> show ?thesis by (simp add: one_place_def)
    qed
    then show ?thesis using True by (simp add: one_place_def)
  next
    case False
    with place obtain y T where yx: "y \<noteq> x" and yH: "elookup H y = Some T" and vT: "v \<in> ftv T"
      by blast
    from op False have uniq: "\<exists>!z. \<exists>B. elookup H z = Some B \<and> v \<in> ftv B"
      by (simp add: one_place_def)
    have "\<exists>!z. \<exists>B. elookup ?HA z = Some B \<and> v \<in> ftv B"
    proof (rule ex1I[of _ y])
      show "\<exists>B. elookup ?HA y = Some B \<and> v \<in> ftv B" using yx yH vT by simp
      fix z
      assume "\<exists>B. elookup ?HA z = Some B \<and> v \<in> ftv B"
      then obtain B where z: "elookup ?HA z = Some B" and vB: "v \<in> ftv B" by blast
      show "z = y"
      proof (cases "z = x")
        case True
        with z vB vA show ?thesis by simp
      next
        case False
        with z have "elookup H z = Some B" by simp
        with uniq yH vT vB show ?thesis by blast
      qed
    qed
    then show ?thesis using False by (simp add: one_place_def)
  qed
  with vF show ?thesis by (simp add: clos_vars_def)
qed

lemma closure_Lam_le:
  assumes c: "closure H F = SE mc t" and AF: "ftv A \<subseteq> F"
  shows "closure (Env (fmupd x A (ebinds H)) (erow H)) F \<preceq>\<^sub>e SE (fmupd x (smono A) mc) t"
  unfolding gen_inst_env_iff
proof
  let ?Q = "clos_vars H F"
  let ?HA = "Env (fmupd x A (ebinds H)) (erow H)"
  let ?Q2 = "clos_vars ?HA F"
  have mc: "mc = fmmap (sgen ?Q) (fmmap smono (ebinds H))"
    and t: "t = (if Inr (erow H) \<in> ?Q then TBnd (erow H) else TFree (erow H))"
    using c closure_SE[of H F] by simp_all
  fix E
  assume "E \<in> sinsts_env (SE (fmupd x (smono A) mc) t)"
  then obtain \<psi> where \<psi>: "valid_inst \<psi>" and E: "E = sinst_env \<psi> (SE (fmupd x (smono A) mc) t)"
    unfolding sinsts_env_def by blast
  let ?\<psi>2 = "srestrict \<psi> ?Q"
  let ?\<theta> = "srestrict ?\<psi>2 ?Q2"
  have \<theta>_img: "vimg ?\<theta> u = (if u \<in> ?Q \<inter> ?Q2 then vimg \<psi> u else var_ty u)" for u
    by (simp add: vimg_srestrict)
  have tl: "tinst \<psi> t = snd ?\<theta> (erow H)"
  proof (cases "Inr (erow H) \<in> ?Q")
    case True
    then have "Inr (erow H) \<in> ?Q2" using AF by (intro clos_vars_upd) simp_all
    then show ?thesis using True t by (simp add: srestrict_def)
  next
    case False
    then show ?thesis using t by (simp add: srestrict_def)
  qed
  have xA: "tsubst ?\<theta> A = A"
  proof (rule tsubst_idle)
    have "u \<notin> ?Q" if "u \<in> ftv A" for u using that AF by (auto simp: clos_vars_def)
    then show "sdom ?\<theta> \<inter> ftv A = {}" by (auto simp: in_sdom_vimg \<theta>_img)
  qed
  have yT: "sinst \<psi> (sgen ?Q (smono T)) = tsubst ?\<theta> T" if yx: "y \<noteq> x" and yH: "elookup H y = Some T" for y T
  proof -
    have "sinst \<psi> (sgen ?Q (smono T)) = tsubst (srestrict \<psi> ?Q) T" by (rule sinst_sgen)
    also have "\<dots> = tsubst ?\<theta> T"
    proof (rule tsubst_cong)
      show "sagree (srestrict \<psi> ?Q) ?\<theta> (ftv T)"
        unfolding sagree_vimg
      proof
        fix u
        assume uT: "u \<in> ftv T"
        show "vimg (srestrict \<psi> ?Q) u = vimg ?\<theta> u"
        proof (cases "u \<in> ?Q")
          case True
          then have "u \<in> ?Q2" using AF yx yH uT by (intro clos_vars_upd) blast+
          then show ?thesis using True by (simp add: vimg_srestrict)
        next
          case False
          then show ?thesis by (simp add: vimg_srestrict)
        qed
      qed
    qed
    finally show ?thesis .
  qed
  have "E = esubst ?\<theta> ?HA"
  proof (rule env_eqI)
    show "erow E = erow (esubst ?\<theta> ?HA)" using E tl by simp
    fix y
    have lkE: "elookup E y = (if y |\<in>| edom (tinst \<psi> t) then elookup (tinst \<psi> t) y
        else map_option (sinst \<psi>) (fmlookup (fmupd x (smono A) mc) y))"
      using E by simp
    have lkH: "elookup (esubst ?\<theta> ?HA) y = (if y |\<in>| edom (snd ?\<theta> (erow H)) then elookup (snd ?\<theta> (erow H)) y
        else map_option (tsubst ?\<theta>) (fmlookup (fmupd x A (ebinds H)) y))"
      by (simp add: elookup_esubst)
    show "elookup E y = elookup (esubst ?\<theta> ?HA) y"
    proof (cases "y |\<in>| edom (tinst \<psi> t)")
      case True
      then show ?thesis using lkE lkH tl by simp
    next
      case False
      show ?thesis
      proof (cases "y = x")
        case True
        then show ?thesis using False lkE lkH tl xA by simp
      next
        case yx: False
        then show ?thesis using False lkE lkH tl mc yT[OF yx] by (cases "elookup H y") simp_all
      qed
    qed
  qed
  then have "E = sinst_env ?\<psi>2 (closure ?HA F)" by (simp only: sinst_env_closure)
  moreover have "valid_inst ?\<psi>2" using \<psi> by (rule valid_inst_srestrict)
  ultimately show "E \<in> sinsts_env (closure ?HA F)" unfolding sinsts_env_def by blast
qed

text \<open>Case Beta1, the second form of rule Lam (note H14): the quantified tail \<open>\<rho>\<close> of the closure,
  unfolded to \<open>{x : A}\<rho>'\<close> in the premise, becomes a fresh tail \<open>\<rho>''\<close> with the prohibited
  variables of \<open>\<rho>'\<close>; the closure of the environment monotype with the binding \<open>{x : A}\<close> and the
  tail \<open>\<rho>''\<close> quantifies \<open>\<rho>''\<close>.\<close>

lemma clos_vars_upd_tail:
  assumes vQ: "v \<in> clos_vars H F" and AF: "ftv A \<subseteq> F" and new: "Inr \<rho>'' \<notin> ftv_env H \<union> F"
    and yx: "y \<noteq> x" and yH: "elookup H y = Some T" and vT: "v \<in> ftv T"
  shows "v \<in> clos_vars (Env (fmupd x A (ebinds H)) \<rho>'') F"
proof -
  let ?HA = "Env (fmupd x A (ebinds H)) \<rho>''"
  have vF: "v \<notin> F" and op: "one_place H v" using vQ by (simp_all add: clos_vars_def)
  have vA: "v \<notin> ftv A" using vF AF by blast
  have "v \<in> ftv_env H" using yH vT ftv_elookup_subset by blast
  then have v\<rho>: "v \<noteq> Inr \<rho>''" using new by blast
  have vt: "v \<noteq> Inr (erow H)"
  proof
    assume "v = Inr (erow H)"
    with op yH vT show False by (simp add: one_place_def)
  qed
  from op vt have uniq: "\<exists>!z. \<exists>B. elookup H z = Some B \<and> v \<in> ftv B"
    by (simp add: one_place_def)
  have "\<exists>!z. \<exists>B. elookup ?HA z = Some B \<and> v \<in> ftv B"
  proof (rule ex1I[of _ y])
    show "\<exists>B. elookup ?HA y = Some B \<and> v \<in> ftv B" using yx yH vT by simp
    fix z
    assume "\<exists>B. elookup ?HA z = Some B \<and> v \<in> ftv B"
    then obtain B where z: "elookup ?HA z = Some B" and vB: "v \<in> ftv B" by blast
    show "z = y"
    proof (cases "z = x")
      case True
      with z vB vA show ?thesis by simp
    next
      case False
      with z have "elookup H z = Some B" by simp
      with uniq yH vT vB show ?thesis by blast
    qed
  qed
  then have "one_place ?HA v" using v\<rho> by (simp add: one_place_def)
  with vF show ?thesis by (simp add: clos_vars_def)
qed

lemma closure_LamU_le:
  assumes c: "closure H F = SE mc (TBnd \<rho>)" and AF: "ftv A \<subseteq> F"
    and new: "Inr \<rho>'' \<notin> ftv_env H \<union> F" and p: "pvar \<rho>'' = pvar \<rho>'"
  shows "closure (Env (fmupd x A (ebinds H)) \<rho>'') F \<preceq>\<^sub>e SE (fmupd x (smono A) mc) (TBnd \<rho>')"
  unfolding gen_inst_env_iff
proof
  let ?Q = "clos_vars H F"
  let ?HA = "Env (fmupd x A (ebinds H)) \<rho>''"
  let ?Q2 = "clos_vars ?HA F"
  have mc: "mc = fmmap (sgen ?Q) (fmmap smono (ebinds H))"
    and tQ: "Inr (erow H) \<in> ?Q"
    using c closure_SE[of H F] by (simp_all split: if_splits)
  have \<rho>''Q2: "Inr \<rho>'' \<in> ?Q2"
  proof -
    have "Inr \<rho>'' \<notin> ftv B" if "elookup ?HA z = Some B" for z B
    proof (cases "z = x")
      case True
      with that AF new show ?thesis by auto
    next
      case False
      with that have "elookup H z = Some B" by simp
      then have "ftv B \<subseteq> ftv_env H" by (rule ftv_elookup_subset)
      with new show ?thesis by blast
    qed
    then have "one_place ?HA (Inr \<rho>'')" by (simp add: one_place_def)
    moreover have "Inr \<rho>'' \<notin> F" using new by blast
    ultimately show ?thesis by (simp add: clos_vars_def)
  qed
  fix E
  assume "E \<in> sinsts_env (SE (fmupd x (smono A) mc) (TBnd \<rho>'))"
  then obtain \<psi> where \<psi>: "valid_inst \<psi>" and E: "E = sinst_env \<psi> (SE (fmupd x (smono A) mc) (TBnd \<rho>'))"
    unfolding sinsts_env_def by blast
  define \<psi>2 where "\<psi>2 = (\<lambda>\<alpha>. if Inl \<alpha> \<in> ?Q then fst \<psi> \<alpha> else TVar \<alpha>,
    \<lambda>r. if r = \<rho>'' then snd \<psi> \<rho>' else if Inr r \<in> ?Q then snd \<psi> r else Env fmempty r)"
  have \<rho>''H: "Inr \<rho>'' \<notin> ?Q" using new clos_vars_ftv by blast
  have \<psi>2_img: "vimg \<psi>2 u = (if u = Inr \<rho>'' then TEnv (snd \<psi> \<rho>') else if u \<in> ?Q then vimg \<psi> u else var_ty u)"
    for u
    using \<rho>''H by (cases u) (auto simp: \<psi>2_def)
  have v\<psi>2: "valid_inst \<psi>2"
  proof -
    have "valid_ty (fst \<psi>2 \<alpha>)" for \<alpha> using \<psi> by (simp add: \<psi>2_def valid_instD)
    moreover have "valid_env (snd \<psi>2 r) \<and> edom (snd \<psi>2 r) |\<inter>| pvar r = {||} \<and> pvar r |\<subseteq>| pvar (erow (snd \<psi>2 r))"
      for r
    proof (cases "r = \<rho>''")
      case True
      have "valid_env (snd \<psi> \<rho>')" "edom (snd \<psi> \<rho>') |\<inter>| pvar \<rho>' = {||}" "pvar \<rho>' |\<subseteq>| pvar (erow (snd \<psi> \<rho>'))"
        using \<psi> by (rule valid_instD)+
      then show ?thesis using True p by (simp add: \<psi>2_def)
    next
      case False
      then show ?thesis using \<psi> by (simp add: \<psi>2_def valid_instD)
    qed
    ultimately show ?thesis by (simp add: valid_inst_def)
  qed
  let ?\<theta> = "srestrict \<psi>2 ?Q2"
  have \<theta>_img: "vimg ?\<theta> u = (if u \<in> ?Q2 then vimg \<psi>2 u else var_ty u)" for u
    by (simp add: vimg_srestrict)
  have tl: "snd ?\<theta> \<rho>'' = snd \<psi> \<rho>'" using \<rho>''Q2 by (simp add: srestrict_def \<psi>2_def)
  have xA: "tsubst ?\<theta> A = A"
  proof (rule tsubst_idle)
    have "vimg ?\<theta> u = var_ty u" if "u \<in> ftv A" for u
    proof -
      have "u \<notin> ?Q" using that AF by (auto simp: clos_vars_def)
      moreover have "u \<noteq> Inr \<rho>''" using that AF new by auto
      ultimately show ?thesis by (simp add: \<theta>_img \<psi>2_img)
    qed
    then show "sdom ?\<theta> \<inter> ftv A = {}" by (auto simp: in_sdom_vimg)
  qed
  have yT: "sinst \<psi> (sgen ?Q (smono T)) = tsubst ?\<theta> T" if yx: "y \<noteq> x" and yH: "elookup H y = Some T" for y T
  proof -
    have "sinst \<psi> (sgen ?Q (smono T)) = tsubst (srestrict \<psi> ?Q) T" by (rule sinst_sgen)
    also have "\<dots> = tsubst ?\<theta> T"
    proof (rule tsubst_cong)
      show "sagree (srestrict \<psi> ?Q) ?\<theta> (ftv T)"
        unfolding sagree_vimg
      proof
        fix u
        assume uT: "u \<in> ftv T"
        have uH: "u \<in> ftv_env H" using yH uT ftv_elookup_subset by blast
        then have u\<rho>: "u \<noteq> Inr \<rho>''" using new by blast
        show "vimg (srestrict \<psi> ?Q) u = vimg ?\<theta> u"
        proof (cases "u \<in> ?Q")
          case True
          then have "u \<in> ?Q2" using AF new yx yH uT by (rule clos_vars_upd_tail)
          then show ?thesis using True u\<rho> by (simp add: vimg_srestrict \<psi>2_img)
        next
          case False
          then show ?thesis using u\<rho> by (simp add: vimg_srestrict \<psi>2_img)
        qed
      qed
    qed
    finally show ?thesis .
  qed
  have "E = esubst ?\<theta> ?HA"
  proof (rule env_eqI)
    show "erow E = erow (esubst ?\<theta> ?HA)" using E tl by simp
    fix y
    have lkE: "elookup E y = (if y |\<in>| edom (snd \<psi> \<rho>') then elookup (snd \<psi> \<rho>') y
        else map_option (sinst \<psi>) (fmlookup (fmupd x (smono A) mc) y))"
      using E by simp
    have lkH: "elookup (esubst ?\<theta> ?HA) y = (if y |\<in>| edom (snd ?\<theta> \<rho>'') then elookup (snd ?\<theta> \<rho>'') y
        else map_option (tsubst ?\<theta>) (fmlookup (fmupd x A (ebinds H)) y))"
      by (simp add: elookup_esubst)
    show "elookup E y = elookup (esubst ?\<theta> ?HA) y"
    proof (cases "y |\<in>| edom (snd \<psi> \<rho>')")
      case True
      then show ?thesis using lkE lkH tl by simp
    next
      case False
      show ?thesis
      proof (cases "y = x")
        case True
        then show ?thesis using False lkE lkH tl xA by simp
      next
        case yx: False
        then show ?thesis using False lkE lkH tl mc yT[OF yx] by (cases "elookup H y") simp_all
      qed
    qed
  qed
  then have "E = sinst_env \<psi>2 (closure ?HA F)" by (simp only: sinst_env_closure)
  with v\<psi>2 show "E \<in> sinsts_env (closure ?HA F)" unfolding sinsts_env_def by blast
qed

subsection \<open>Separated outermost-quantified environment types\<close>

text \<open>Formalization only (note H14).  In a separated type every bound variable of either kind
  occurs in one place: the bindings have disjoint sets of bound variables, and a quantified
  tail does not occur in the bindings (Definition 17), so that the instances of the bindings
  and of the tail can be chosen independently.\<close>

primrec separated :: "senv \<Rightarrow> bool" where
  "separated (SE m t) \<longleftrightarrow> tail_only (SE m t) \<and>
     (\<forall>x y \<sigma> \<tau>. fmlookup m x = Some \<sigma> \<longrightarrow> fmlookup m y = Some \<tau> \<longrightarrow> x \<noteq> y \<longrightarrow> Btv \<sigma> \<inter> Btv \<tau> = {})"

lemma separated_collect: "separated (qcollect \<Gamma>)"
proof (cases \<Gamma>)
  case (EP m T)
  have "Btv \<sigma> \<inter> Btv \<tau> = {}"
    if x: "fmlookup (fmmap_keys (\<lambda>x \<sigma>. srename (\<lambda>i. prod_encode (x, i)) (collect_ren x) \<sigma>) m) x = Some \<sigma>"
      and y: "fmlookup (fmmap_keys (\<lambda>x \<sigma>. srename (\<lambda>i. prod_encode (x, i)) (collect_ren x) \<sigma>) m) y = Some \<tau>"
      and xy: "x \<noteq> y" for x y \<sigma> \<tau>
  proof -
    from x obtain \<sigma>0 where \<sigma>: "\<sigma> = srename (\<lambda>i. prod_encode (x, i)) (collect_ren x) \<sigma>0" by auto
    from y obtain \<tau>0 where \<tau>: "\<tau> = srename (\<lambda>i. prod_encode (y, i)) (collect_ren y) \<tau>0" by auto
    show ?thesis
    proof (rule ccontr)
      assume "Btv \<sigma> \<inter> Btv \<tau> \<noteq> {}"
      then obtain u where u\<sigma>: "u \<in> Btv \<sigma>" and u\<tau>: "u \<in> Btv \<tau>" by blast
      show False
      proof (cases u)
        case (Inl i)
        with u\<sigma> u\<tau> \<sigma> \<tau> xy show False by (auto simp: Inl_in_map_sum_image)
      next
        case (Inr r)
        with u\<sigma> u\<tau> \<sigma> \<tau> xy show False by (auto simp: Inr_in_map_sum_image)
      qed
    qed
  qed
  moreover have "tail_only (qcollect \<Gamma>)" by (rule tail_only_collect)
  ultimately show ?thesis using EP by simp
qed

lemma separated_closure: "separated (closure H F)"
proof -
  let ?Q = "clos_vars H F"
  have disj: "Btv (sgen ?Q (smono Tx)) \<inter> Btv (sgen ?Q (smono Ty)) = {}"
    if x: "elookup H x = Some Tx" and y: "elookup H y = Some Ty" and xy: "x \<noteq> y" for x y Tx Ty
  proof -
    have False if v: "v \<in> ?Q" and vx: "v \<in> ftv Tx" and vy: "v \<in> ftv Ty" for v
    proof -
      from v have op: "one_place H v" by (simp add: clos_vars_def)
      show False
      proof (cases "v = Inr (erow H)")
        case True
        with op x vx show False by (simp add: one_place_def)
      next
        case False
        with op have "\<exists>!z. \<exists>B. elookup H z = Some B \<and> v \<in> ftv B" by (simp add: one_place_def)
        with x vx y vy xy show False by blast
      qed
    qed
    then show ?thesis by (auto simp: Btv_sgen_smono)
  qed
  have "Btv \<sigma> \<inter> Btv \<tau> = {}"
    if "fmlookup (fmmap (sgen ?Q) (fmmap smono (ebinds H))) x = Some \<sigma>"
      and "fmlookup (fmmap (sgen ?Q) (fmmap smono (ebinds H))) y = Some \<tau>" and xy: "x \<noteq> y" for x y \<sigma> \<tau>
  proof -
    from that(1,2) obtain Tx Ty where "elookup H x = Some Tx" "\<sigma> = sgen ?Q (smono Tx)"
      and "elookup H y = Some Ty" "\<tau> = sgen ?Q (smono Ty)"
      by auto
    with disj xy show ?thesis by blast
  qed
  moreover have "tail_only (closure H F)" by (rule tail_only_closure)
  ultimately show ?thesis unfolding closure_SE by simp
qed

lemma separated_Lam:
  assumes sep: "separated (SE (fmupd x c m) t)"
  shows "separated (SE (fmupd x (smono A) m) t)"
proof -
  have "tail_only (SE (fmupd x c m) t)" using sep by simp
  then have "tail_only (SE (fmupd x (smono A) m) t)"
    by (cases t) (auto simp: tail_only_TBnd split: if_splits)
  moreover have "Btv \<sigma> \<inter> Btv \<tau> = {}"
    if y: "fmlookup (fmupd x (smono A) m) y = Some \<sigma>" and z: "fmlookup (fmupd x (smono A) m) z = Some \<tau>"
      and yz: "y \<noteq> z" for y z \<sigma> \<tau>
  proof (cases "y = x \<or> z = x")
    case True
    with y z show ?thesis by auto
  next
    case False
    with y z have "fmlookup (fmupd x c m) y = Some \<sigma>" "fmlookup (fmupd x c m) z = Some \<tau>"
      by simp_all
    with sep yz show ?thesis by simp
  qed
  ultimately show ?thesis by simp
qed

lemma separated_LamU:
  assumes sep: "separated (SE m (TBnd \<rho>))" and new: "Inr \<rho>' \<notin> Btv_env (SE m (TBnd \<rho>))"
  shows "separated (SE (fmupd x (smono A) m) (TBnd \<rho>'))"
proof -
  have "tail_only (SE (fmupd x (smono A) m) (TBnd \<rho>'))" using new by (rule tail_only_upd_fresh)
  moreover have "Btv \<sigma> \<inter> Btv \<tau> = {}"
    if y: "fmlookup (fmupd x (smono A) m) y = Some \<sigma>" and z: "fmlookup (fmupd x (smono A) m) z = Some \<tau>"
      and yz: "y \<noteq> z" for y z \<sigma> \<tau>
  proof (cases "y = x \<or> z = x")
    case True
    with y z show ?thesis by auto
  next
    case False
    with y z have "fmlookup m y = Some \<sigma>" "fmlookup m z = Some \<tau>" by simp_all
    with sep yz show ?thesis by simp
  qed
  ultimately show ?thesis by simp
qed

text \<open>The instances of a type are instances of its distribution, and for a separated type the
  converse holds.\<close>

lemma sinsts_env_sub_epinsts_dist: "sinsts_env \<epsilon> \<subseteq> epinsts (dist \<epsilon>)"
proof -
  obtain m t where \<epsilon>: "\<epsilon> = SE m t" by (cases \<epsilon>)
  have "sinsts_env (qcollect (dist \<epsilon>)) = epinsts (dist \<epsilon>)" by (rule sinsts_env_collect)
  show ?thesis
  proof
    fix E
    assume "E \<in> sinsts_env \<epsilon>"
    then obtain \<phi> where \<phi>: "valid_inst \<phi>" and E: "E = sinst_env \<phi> \<epsilon>"
      unfolding sinsts_env_def by blast
    let ?E' = "tinst \<phi> t"
    have t: "tail_inst_ok (eptpvar (dist_tail t)) ?E'"
    proof (cases t)
      case (TFree \<rho>)
      then show ?thesis by (simp add: tail_inst_ok_def)
    next
      case (TBnd \<rho>)
      have "valid_env (snd \<phi> \<rho>)" "edom (snd \<phi> \<rho>) |\<inter>| pvar \<rho> = {||}" "pvar \<rho> |\<subseteq>| pvar (erow (snd \<phi> \<rho>))"
        using \<phi> by (rule valid_instD)+
      then show ?thesis using TBnd by (simp add: tail_inst_ok_def)
    qed
    have f: "?E' = Env fmempty \<rho>" if "dist_tail t = PFree \<rho>" for \<rho>
      using that by (cases t) simp_all
    have "E \<in> epinsts_free (m ++\<^sub>f fmmap smono (ebinds ?E')) (erow ?E')"
      unfolding epinsts_free_def
    proof (intro CollectI conjI allI impI)
      show "erow E = erow ?E'" using E \<epsilon> by simp
      show "edom E = fmdom (m ++\<^sub>f fmmap smono (ebinds ?E'))" using E \<epsilon> by simp
      fix y \<sigma>
      assume y: "fmlookup (m ++\<^sub>f fmmap smono (ebinds ?E')) y = Some \<sigma>"
      show "\<exists>A. elookup E y = Some A \<and> A \<in> sinsts \<sigma>"
      proof (cases "y |\<in>| edom ?E'")
        case True
        with y obtain C where "elookup ?E' y = Some C" "\<sigma> = smono C" by auto
        then show ?thesis using True E \<epsilon> by simp
      next
        case False
        with y have "fmlookup m y = Some \<sigma>" by simp
        then have "elookup E y = Some (sinst \<phi> \<sigma>)" using False E \<epsilon> by simp
        moreover have "sinst \<phi> \<sigma> \<in> sinsts \<sigma>" using \<phi> by (rule sinst_in_sinsts)
        ultimately show ?thesis by blast
      qed
    qed
    then have "E \<in> epinsts (EP m (dist_tail t))" using t f by (rule epinsts_I)
    then show "E \<in> epinsts (dist \<epsilon>)" using \<epsilon> by simp
  qed
qed

lemma epinsts_dist_sub_sinsts_env:
  assumes sep: "separated \<epsilon>"
  shows "epinsts (dist \<epsilon>) \<subseteq> sinsts_env \<epsilon>"
proof
  fix E
  assume E: "E \<in> epinsts (dist \<epsilon>)"
  obtain m t where \<epsilon>: "\<epsilon> = SE m t" by (cases \<epsilon>)
  have to: "tail_only (SE m t)" and sep_m: "\<And>x y \<sigma> \<tau>. fmlookup m x = Some \<sigma> \<Longrightarrow> fmlookup m y = Some \<tau> \<Longrightarrow>
      x \<noteq> y \<Longrightarrow> Btv \<sigma> \<inter> Btv \<tau> = {}"
    using sep \<epsilon> by simp_all
  have "E \<in> epinsts (EP m (dist_tail t))" using E \<epsilon> by simp
  then obtain E' where E1: "E \<in> epinsts_free (m ++\<^sub>f fmmap smono (ebinds E')) (erow E')"
    and ti: "tail_inst_ok (eptpvar (dist_tail t)) E'" and f: "\<And>\<rho>. dist_tail t = PFree \<rho> \<Longrightarrow> E' = Env fmempty \<rho>"
    by (rule epinsts_E) blast
  obtain \<phi>s where \<phi>s: "\<And>x. valid_inst (\<phi>s x)"
    and lk: "\<And>x \<sigma>. fmlookup (m ++\<^sub>f fmmap smono (ebinds E')) x = Some \<sigma> \<Longrightarrow>
      elookup E x = Some (sinst (\<phi>s x) \<sigma>)"
    using E1 by (rule epinsts_free_choice) blast
  have own: "x = y" if "fmlookup m x = Some \<sigma>" "fmlookup m y = Some \<tau>" "v \<in> Btv \<sigma>" "v \<in> Btv \<tau>"
    for x y \<sigma> \<tau> v
    using sep_m[OF that(1,2)] that(3,4) by blast
  define owner where "owner v = (SOME x. \<exists>\<sigma>. fmlookup m x = Some \<sigma> \<and> v \<in> Btv \<sigma>)" for v
  have owner: "owner v = x" if "fmlookup m x = Some \<sigma>" "v \<in> Btv \<sigma>" for x \<sigma> v
  proof -
    have ex: "\<exists>x \<sigma>. fmlookup m x = Some \<sigma> \<and> v \<in> Btv \<sigma>" using that by blast
    have "\<exists>\<sigma>. fmlookup m (owner v) = Some \<sigma> \<and> v \<in> Btv \<sigma>"
      unfolding owner_def using ex by (rule someI_ex)
    then obtain \<sigma>' where "fmlookup m (owner v) = Some \<sigma>'" "v \<in> Btv \<sigma>'" by blast
    then show ?thesis using own that by blast
  qed
  define \<phi> where "\<phi> = (\<lambda>i. fst (\<phi>s (owner (Inl i))) i,
    \<lambda>r. if t = TBnd r then E' else snd (\<phi>s (owner (Inr r))) r)"
  have \<phi>_bnd: "vimg \<phi> v = vimg (\<phi>s x) v" if x: "fmlookup m x = Some \<sigma>" and v: "v \<in> Btv \<sigma>" for x \<sigma> v
  proof (cases v)
    case (Inl i)
    then show ?thesis using owner[OF x v] by (simp add: \<phi>_def)
  next
    case (Inr r)
    have "t \<noteq> TBnd r"
    proof
      assume "t = TBnd r"
      with to x v Inr show False by (simp add: tail_only_TBnd)
    qed
    then show ?thesis using Inr owner[OF x v] by (simp add: \<phi>_def)
  qed
  have \<phi>_tail: "tinst \<phi> t = E'"
  proof (cases t)
    case (TFree \<rho>)
    then show ?thesis using f by simp
  next
    case (TBnd \<rho>)
    then show ?thesis by (simp add: \<phi>_def)
  qed
  have v\<phi>: "valid_inst \<phi>"
  proof -
    have "valid_ty (fst \<phi> i)" for i using \<phi>s by (simp add: \<phi>_def valid_instD)
    moreover have "valid_env (snd \<phi> r) \<and> edom (snd \<phi> r) |\<inter>| pvar r = {||} \<and> pvar r |\<subseteq>| pvar (erow (snd \<phi> r))"
      for r
    proof (cases "t = TBnd r")
      case True
      then show ?thesis using ti by (simp add: \<phi>_def tail_inst_ok_def)
    next
      case False
      then show ?thesis using \<phi>s[of "owner (Inr r)"] by (simp add: \<phi>_def valid_instD)
    qed
    ultimately show ?thesis by (simp add: valid_inst_def)
  qed
  have "sinst_env \<phi> \<epsilon> = E"
  proof (rule env_eqI)
    show "erow (sinst_env \<phi> \<epsilon>) = erow E" using E1 \<epsilon> \<phi>_tail by (simp add: epinsts_free_def)
    fix y
    show "elookup (sinst_env \<phi> \<epsilon>) y = elookup E y"
    proof (cases "y |\<in>| edom E'")
      case True
      then obtain C where C: "elookup E' y = Some C"
        by (cases "elookup E' y") (simp_all add: elookup_None_iff)
      then have "fmlookup (m ++\<^sub>f fmmap smono (ebinds E')) y = Some (smono C)" using True by simp
      then have "elookup E y = Some C" using lk by fastforce
      then show ?thesis using True C \<epsilon> \<phi>_tail by simp
    next
      case False
      show ?thesis
      proof (cases "fmlookup m y")
        case None
        then have "y |\<notin>| edom E" using E1 False by (auto simp: epinsts_free_def fmdom_notI)
        then have "elookup E y = None" by (simp add: elookup_None_iff)
        then show ?thesis using None False \<epsilon> \<phi>_tail by simp
      next
        case (Some \<sigma>)
        then have "elookup E y = Some (sinst (\<phi>s y) \<sigma>)" using lk[of y \<sigma>] False by simp
        moreover have "sinst \<phi> \<sigma> = sinst (\<phi>s y) \<sigma>" by (rule sinst_cong) (rule \<phi>_bnd[OF Some])
        ultimately show ?thesis using Some False \<epsilon> \<phi>_tail by simp
      qed
    qed
  qed
  with v\<phi> show "E \<in> sinsts_env \<epsilon>" unfolding sinsts_env_def by blast
qed

lemma separated_insts_eq:
  assumes "separated \<epsilon>"
  shows "sinsts_env \<epsilon> = sinsts_env (qcollect (dist \<epsilon>))"
  using sinsts_env_sub_epinsts_dist[of \<epsilon>] epinsts_dist_sub_sinsts_env[OF assms]
  by (auto simp: sinsts_env_collect)

text \<open>Case Beta2: a separated type has an instance with fresh variables whose closure is at
  least as general as the type.\<close>

lemma separated_fresh_inst:
  assumes sep: "separated \<epsilon>" and v: "valid_senv \<epsilon>" and X: "finite X" and FX: "F \<subseteq> X"
    and EX: "Ftv_env \<epsilon> \<subseteq> X"
  obtains \<phi> where "valid_inst \<phi>" and "closure (sinst_env \<phi> \<epsilon>) F \<preceq>\<^sub>e \<epsilon>"
proof -
  let ?E = "fresh_env_inst X (dist \<epsilon>)"
  have GX: "Ftv_ep (dist \<epsilon>) \<subseteq> X" using EX by simp
  have le: "closure ?E F \<preceq>\<^sub>e qcollect (dist \<epsilon>)"
    using X FX GX by (rule closure_fresh_inst) (simp add: v)
  have "?E \<in> epinsts (dist \<epsilon>)" by (rule fresh_env_inst_epinsts)
  then have "?E \<in> sinsts_env \<epsilon>" using epinsts_dist_sub_sinsts_env[OF sep] by blast
  then obtain \<phi> where \<phi>: "valid_inst \<phi>" and E\<phi>: "?E = sinst_env \<phi> \<epsilon>"
    unfolding sinsts_env_def by blast
  have "qcollect (dist \<epsilon>) \<preceq>\<^sub>e \<epsilon>"
    using sinsts_env_sub_epinsts_dist[of \<epsilon>] by (simp add: gen_inst_env_iff sinsts_env_collect)
  with le have "closure ?E F \<preceq>\<^sub>e \<epsilon>" by (auto simp: gen_inst_env_iff)
  then have "closure (sinst_env \<phi> \<epsilon>) F \<preceq>\<^sub>e \<epsilon>" by (simp only: E\<phi>)
  with \<phi> show ?thesis by (rule that)
qed


subsection \<open>The cases of the substitution rules and the beta rules\<close>

lemma valid_env_fmupd:
  assumes "valid_env H" and "x |\<in>| pvar r" and "edom H |\<subseteq>| pvar r" and "valid_ty A"
  shows "valid_env (Env (fmupd x A (ebinds H)) r)"
  using assms by (auto simp: valid_env_iff_lookup)

lemma assoc_step:
  assumes N: "\<epsilon> \<triangleright> N : TEnv H1" and M: "closure H1 (Ftv_env \<epsilon>) \<triangleright> M : TEnv H2"
    and L: "closure H2 (Ftv_env (closure H1 (Ftv_env \<epsilon>))) \<triangleright> L : A"
  shows "\<epsilon> \<triangleright> Comp L (Comp M N) : A"
proof -
  let ?\<epsilon>1 = "closure H1 (Ftv_env \<epsilon>)"
  have H2: "valid_env H2" using sdtyping_valid[OF M] by simp
  obtain \<theta> where \<theta>: "valid_subst \<theta>"
    and ag: "\<forall>v. v \<notin> clos_vars H2 (Ftv_env ?\<epsilon>1) \<longrightarrow> vimg \<theta> v = var_ty v"
    and le: "closure (esubst \<theta> H2) (Ftv_env \<epsilon>) \<preceq>\<^sub>e closure H2 (Ftv_env ?\<epsilon>1)"
    by (rule closure_rename[OF H2 finite_Ftv_env])
  have idle: "ssubst_env \<theta> ?\<epsilon>1 = ?\<epsilon>1"
    using ag by (rule ssubst_env_ren_idle) (auto simp: clos_vars_def)
  have "ssubst_env \<theta> ?\<epsilon>1 \<triangleright> M : tsubst \<theta> (TEnv H2)" using M \<theta> by (rule Lemma_8)
  then have M': "?\<epsilon>1 \<triangleright> M : TEnv (esubst \<theta> H2)" by (simp only: idle tsubst.simps)
  have MN: "\<epsilon> \<triangleright> Comp M N : TEnv (esubst \<theta> H2)" using N M' by (rule sdtyping.Comp)
  have vH2: "valid_env (esubst \<theta> H2)" using \<theta> H2 by (rule valid_esubst)
  have "closure (esubst \<theta> H2) (Ftv_env \<epsilon>) \<triangleright> L : A"
    using L le by (rule Lemma_3) (simp_all add: vH2 tail_only_closure)
  with MN show ?thesis by (rule sdtyping.Comp)
qed

lemma idl_step:
  assumes M: "\<epsilon> \<triangleright> M : TEnv H" and Id: "closure H (Ftv_env \<epsilon>) \<triangleright> Id : T"
  shows "\<epsilon> \<triangleright> M : T"
proof -
  from Id obtain \<phi> where T: "T = TEnv (sinst_env \<phi> (closure H (Ftv_env \<epsilon>)))" and \<phi>: "valid_inst \<phi>"
    by (auto elim: sdtyping_IdE)
  let ?\<theta> = "srestrict \<phi> (clos_vars H (Ftv_env \<epsilon>))"
  have \<theta>: "valid_subst ?\<theta>" using \<phi> by (rule valid_subst_srestrict_inst) simp
  have "ssubst_env ?\<theta> \<epsilon> \<triangleright> M : tsubst ?\<theta> (TEnv H)" using M \<theta> by (rule Lemma_8)
  then have "\<epsilon> \<triangleright> M : TEnv (esubst ?\<theta> H)" by (simp only: closure_subst_idle tsubst.simps)
  then show ?thesis using T by (simp add: sinst_env_closure)
qed

lemma idr_step:
  assumes Id: "\<epsilon> \<triangleright> Id : TEnv H" and M: "closure H (Ftv_env \<epsilon>) \<triangleright> M : T"
  shows "\<epsilon> \<triangleright> M : T"
proof -
  from Id obtain \<phi> where H: "H = sinst_env \<phi> \<epsilon>" and \<phi>: "valid_inst \<phi>"
    and v: "valid_senv \<epsilon>" and to: "tail_only \<epsilon>"
    by (auto elim: sdtyping_IdE)
  have "\<epsilon> \<preceq>\<^sub>e closure H (Ftv_env \<epsilon>)" using closure_Id_le[OF \<phi>] by (simp only: H)
  with M show ?thesis using v to by (rule Lemma_3)
qed

lemma varref_step:
  assumes M: "\<epsilon> \<triangleright> M : B" and V: "closure (\<lbrace>x : B\<rbrace> H') (Ftv_env \<epsilon>) \<triangleright> Var x : T"
  shows "\<epsilon> \<triangleright> M : T"
proof -
  let ?H = "\<lbrace>x : B\<rbrace> H'"
  from V obtain \<phi> where \<phi>: "valid_inst \<phi>"
    and lk: "elookup (esubst (srestrict \<phi> (clos_vars ?H (Ftv_env \<epsilon>))) ?H) x = Some T"
    by (rule closure_Var_inv)
  let ?\<theta> = "srestrict \<phi> (clos_vars ?H (Ftv_env \<epsilon>))"
  have \<theta>: "valid_subst ?\<theta>" using \<phi> by (rule valid_subst_srestrict_inst) simp
  have vH: "valid_env ?H" using sdtyping_valid[OF V] by simp
  have "elookup (esubst ?\<theta> ?H) x = Some (tsubst ?\<theta> B)"
    using \<theta> vH by (rule elookup_esubst_valid) simp
  then have T: "T = tsubst ?\<theta> B" using lk by simp
  have "ssubst_env ?\<theta> \<epsilon> \<triangleright> M : tsubst ?\<theta> B" using M \<theta> by (rule Lemma_8)
  then show ?thesis by (simp only: closure_subst_idle T)
qed

text \<open>Case VarSkip: the instance of the closure that gives the type of \<open>y\<close> is applied to the
  type of \<open>N\<close> by Lemma 8.  If \<open>y\<close> comes from a quantified tail of the closure, this is the
  substitution of the tail by an environment monotype that binds \<open>y\<close> (note H14).\<close>

lemma varskip_step:
  assumes N: "\<epsilon> \<triangleright> N : TEnv (\<lbrace>x : C\<rbrace> H')" and V: "closure (\<lbrace>x : B\<rbrace> H') (Ftv_env \<epsilon>) \<triangleright> Var y : T"
    and xy: "x \<noteq> y" and xH': "x |\<notin>| edom H'"
  shows "\<epsilon> \<triangleright> Comp (Var y) N : T"
proof -
  let ?HB = "\<lbrace>x : B\<rbrace> H'"
  from V obtain \<phi> where \<phi>: "valid_inst \<phi>"
    and lk: "elookup (esubst (srestrict \<phi> (clos_vars ?HB (Ftv_env \<epsilon>))) ?HB) y = Some T"
    by (rule closure_Var_inv)
  let ?\<theta> = "srestrict \<phi> (clos_vars ?HB (Ftv_env \<epsilon>))"
  let ?H = "esubst ?\<theta> (\<lbrace>x : C\<rbrace> H')"
  have \<theta>: "valid_subst ?\<theta>" using \<phi> by (rule valid_subst_srestrict_inst) simp
  have "ssubst_env ?\<theta> \<epsilon> \<triangleright> N : tsubst ?\<theta> (TEnv (\<lbrace>x : C\<rbrace> H'))" using N \<theta> by (rule Lemma_8)
  then have N': "\<epsilon> \<triangleright> N : TEnv ?H" by (simp only: closure_subst_idle tsubst.simps)
  have "valid_ty (TEnv (\<lbrace>x : C\<rbrace> H'))" using sdtyping_valid[OF N] by simp
  then have px: "x |\<in>| pvar (erow H')" using xH' by (simp add: valid_env_ext)
  have "elookup ?H y = elookup (esubst ?\<theta> ?HB) y" using esubst_ext[OF \<theta> px] xy by simp
  then have lkH: "elookup ?H y = Some T" using lk by simp
  have vH: "valid_env ?H" using sdtyping_valid[OF N'] by simp
  have "closure ?H (Ftv_env \<epsilon>) \<triangleright> Var y : T" using vH lkH by (rule Var_closure)
  with N' show ?thesis by (rule sdtyping.Comp)
qed

text \<open>Case Beta1.  The variables quantified by the closure are first renamed apart from the
  type \<open>A\<close> of the argument.  If \<open>\<lambda>x.M\<close> is typed by the first form of rule Lam, the closure binds
  \<open>x\<close>; if it is typed by the second form, the quantified tail \<open>\<rho>\<close> of the closure is substituted
  by \<open>{x : \<alpha>}\<rho>''\<close> with a fresh \<open>\<rho>''\<close> (Lemma 8), which makes the binding of \<open>x\<close> explicit in the
  type of \<open>L\<close> (note H14).  Then rule Extn gives \<open>(N/x)\<cdot>L\<close> a type whose closure is at least as
  general as the premise context of rule Lam.\<close>

lemma beta_step:
  assumes L: "\<epsilon> \<triangleright> L : TEnv H" and Lam: "closure H (Ftv_env \<epsilon>) \<triangleright> Lam x M : A \<rightarrow> B"
    and N: "\<epsilon> \<triangleright> N : A"
  shows "\<epsilon> \<triangleright> Comp M (Extn N x L) : B"
proof -
  let ?F = "Ftv_env \<epsilon>"
  let ?F' = "?F \<union> ftv A"
  have H: "valid_env H" using sdtyping_valid[OF L] by simp
  have vA: "valid_ty A" using sdtyping_valid[OF N] by simp
  have finF': "finite ?F'" by simp
  obtain \<theta> where \<theta>: "valid_subst \<theta>" and ag: "\<forall>v. v \<notin> clos_vars H ?F \<longrightarrow> vimg \<theta> v = var_ty v"
    and le: "closure (esubst \<theta> H) ?F' \<preceq>\<^sub>e closure H ?F"
    by (rule closure_rename[OF H finF'])
  let ?H = "esubst \<theta> H"
  have idle: "ssubst_env \<theta> \<epsilon> = \<epsilon>"
    using ag by (rule ssubst_env_ren_idle) (auto simp: clos_vars_def)
  have "ssubst_env \<theta> \<epsilon> \<triangleright> L : tsubst \<theta> (TEnv H)" using L \<theta> by (rule Lemma_8)
  then have L': "\<epsilon> \<triangleright> L : TEnv ?H" by (simp only: idle tsubst.simps)
  have vH: "valid_env ?H" using \<theta> H by (rule valid_esubst)
  have dH: "edom ?H |\<subseteq>| pvar (erow ?H)" using vH by (rule valid_env_edom_pvar)
  have Lam': "closure ?H ?F' \<triangleright> Lam x M : A \<rightarrow> B"
    using Lam le by (rule Lemma_3) (simp_all add: vH tail_only_closure)
  have AF': "ftv A \<subseteq> ?F'" by blast
  have mono: "closure HA ?F \<preceq>\<^sub>e closure HA ?F'" for HA by (rule closure_gen_inst_mono) blast
  have cases: "(\<exists>c m t. closure ?H ?F' = SE (fmupd x c m) t \<and> SE (fmupd x (smono A) m) t \<triangleright> M : B) \<or>
      (\<exists>m \<rho> \<rho>'. closure ?H ?F' = SE m (TBnd \<rho>) \<and> SE (fmupd x (smono A) m) (TBnd \<rho>') \<triangleright> M : B \<and>
         x |\<notin>| fmdom m \<and> x |\<notin>| pvar \<rho> \<and> pvar \<rho>' = finsert x (pvar \<rho>))"
    using Lam' by (elim sdtyping_LamE) auto
  show ?thesis
    using cases
  proof (elim disjE exE conjE)
    fix c m t
    assume c: "closure ?H ?F' = SE (fmupd x c m) t" and P: "SE (fmupd x (smono A) m) t \<triangleright> M : B"
    have bs: "fmupd x c m = fmmap (sgen (clos_vars ?H ?F')) (fmmap smono (ebinds ?H))"
      using c closure_SE[of ?H ?F'] by simp
    have "x |\<in>| fmdom (fmupd x c m)" by simp
    then have xH: "x |\<in>| edom ?H" by (simp only: bs) simp
    then obtain C where C: "elookup ?H x = Some C"
      by (cases "elookup ?H x") (simp_all add: elookup_None_iff)
    let ?HA = "Env (fmupd x A (ebinds ?H)) (erow ?H)"
    have mm: "fmupd x (smono A) (fmupd x c m) = fmupd x (smono A) m" by (rule fmap_ext) simp
    have "closure ?HA ?F' \<preceq>\<^sub>e SE (fmupd x (smono A) (fmupd x c m)) t"
      using c AF' by (rule closure_Lam_le)
    then have le1: "closure ?HA ?F' \<preceq>\<^sub>e SE (fmupd x (smono A) m) t" by (simp only: mm)
    have vHA: "valid_env ?HA" using vH _ dH vA by (rule valid_env_fmupd) (use xH dH in blast)
    have "closure ?HA ?F' \<triangleright> M : B"
      using P le1 by (rule Lemma_3) (simp_all only: valid_closure vHA tail_only_closure)
    then have M': "closure ?HA ?F \<triangleright> M : B"
      using mono by (rule Lemma_3) (simp_all only: valid_closure vHA tail_only_closure)
    have eqH: "?H = \<lbrace>x : C\<rbrace> env_drop x ?H" using C by (simp add: env_ext_drop)
    have eqA: "\<lbrace>x : A\<rbrace> env_drop x ?H = ?HA" by (cases ?H) simp
    have "\<epsilon> \<triangleright> L : TEnv (\<lbrace>x : C\<rbrace> env_drop x ?H)" using L' by (simp only: eqH[symmetric])
    with N have "\<epsilon> \<triangleright> Extn N x L : TEnv (\<lbrace>x : A\<rbrace> env_drop x ?H)" by (rule sdtyping.Extn) simp
    then have "\<epsilon> \<triangleright> Extn N x L : TEnv ?HA" by (simp only: eqA)
    then show ?thesis using M' by (rule sdtyping.Comp)
  next
    fix m \<rho> \<rho>'
    assume c: "closure ?H ?F' = SE m (TBnd \<rho>)" and P: "SE (fmupd x (smono A) m) (TBnd \<rho>') \<triangleright> M : B"
      and xm: "x |\<notin>| fmdom m" and x\<rho>: "x |\<notin>| pvar \<rho>" and p: "pvar \<rho>' = finsert x (pvar \<rho>)"
    have bs: "m = fmmap (sgen (clos_vars ?H ?F')) (fmmap smono (ebinds ?H))"
      and tQ: "Inr (erow ?H) \<in> clos_vars ?H ?F'" and \<rho>: "\<rho> = erow ?H"
      using c closure_SE[of ?H ?F'] by (simp_all split: if_splits)
    have xH: "x |\<notin>| edom ?H" using xm bs by simp
    have fin: "finite (ftv_env ?H \<union> ?F')" by simp
    obtain \<rho>'' where new: "Inr \<rho>'' \<notin> ftv_env ?H \<union> ?F'" and p'': "pvar \<rho>'' = pvar \<rho>'"
      by (rule fresh_evar_set[OF fin])
    let ?E0 = "\<lbrace>x : TVar 0\<rbrace> Env fmempty \<rho>''"
    let ?\<theta>0 = "esingle \<rho> ?E0"
    have v0: "valid_subst ?\<theta>0"
      using x\<rho> p p'' by (auto simp: valid_esingle_iff)
    have \<rho>F: "Inr \<rho> \<notin> ?F" using tQ \<rho> by (simp add: clos_vars_def)
    have idle0: "ssubst_env ?\<theta>0 \<epsilon> = \<epsilon>"
      using \<rho>F sdom_esingle[of \<rho> ?E0] by (intro ssubst_env_idle) blast
    have "ssubst_env ?\<theta>0 \<epsilon> \<triangleright> L : tsubst ?\<theta>0 (TEnv ?H)" using L' v0 by (rule Lemma_8)
    then have L0: "\<epsilon> \<triangleright> L : TEnv (esubst ?\<theta>0 ?H)" by (simp only: idle0 tsubst.simps)
    have notb: "Inr \<rho> \<notin> ftv T" if "elookup ?H y = Some T" for y T
      using tQ that \<rho> by (simp add: clos_vars_def one_place_def)
    have bs0: "fmmap (tsubst ?\<theta>0) (ebinds ?H) = ebinds ?H"
    proof (rule fmap.map_ident_strong)
      fix T
      assume "T \<in> fmran' (ebinds ?H)"
      then obtain y where "elookup ?H y = Some T" by (auto simp: fmlookup_ran'_iff)
      then show "tsubst ?\<theta>0 T = T" by (intro tsubst_esingle_idle notb)
    qed
    have eq0: "esubst ?\<theta>0 ?H = \<lbrace>x : TVar 0\<rbrace> Env (ebinds ?H) \<rho>''"
    proof -
      have "esubst ?\<theta>0 ?H = Env (fmmap (tsubst ?\<theta>0) (ebinds ?H) ++\<^sub>f ebinds (snd ?\<theta>0 (erow ?H)))
          (erow (snd ?\<theta>0 (erow ?H)))"
        by (cases ?H) simp
      also have "\<dots> = Env (ebinds ?H ++\<^sub>f fmupd x (TVar 0) fmempty) \<rho>''"
        using bs0 \<rho> by (simp add: esingle_def)
      also have "ebinds ?H ++\<^sub>f fmupd x (TVar 0) fmempty = fmupd x (TVar 0) (ebinds ?H)"
        by (rule fmap_ext) simp
      finally show ?thesis by simp
    qed
    let ?HA = "Env (fmupd x A (ebinds ?H)) \<rho>''"
    have "\<epsilon> \<triangleright> L : TEnv (\<lbrace>x : TVar 0\<rbrace> Env (ebinds ?H) \<rho>'')" using L0 by (simp only: eq0)
    with N have "\<epsilon> \<triangleright> Extn N x L : TEnv (\<lbrace>x : A\<rbrace> Env (ebinds ?H) \<rho>'')"
      by (rule sdtyping.Extn) (simp add: xH)
    then have ExtnL: "\<epsilon> \<triangleright> Extn N x L : TEnv ?HA" by simp
    have le1: "closure ?HA ?F' \<preceq>\<^sub>e SE (fmupd x (smono A) m) (TBnd \<rho>')"
      using c AF' new p'' by (rule closure_LamU_le)
    have vHA: "valid_env ?HA"
    proof (rule valid_env_fmupd[OF vH])
      show "x |\<in>| pvar \<rho>''" using p p'' by simp
      show "edom ?H |\<subseteq>| pvar \<rho>''" using dH \<rho> p p'' by auto
    qed (rule vA)
    have "closure ?HA ?F' \<triangleright> M : B"
      using P le1 by (rule Lemma_3) (simp_all only: valid_closure vHA tail_only_closure)
    then have M': "closure ?HA ?F \<triangleright> M : B"
      using mono by (rule Lemma_3) (simp_all only: valid_closure vHA tail_only_closure)
    from ExtnL M' show ?thesis by (rule sdtyping.Comp)
  qed
qed

lemma beta2_step:
  assumes sep: "separated \<epsilon>" and Lam: "\<epsilon> \<triangleright> Lam x M : A \<rightarrow> B" and N: "\<epsilon> \<triangleright> N : A"
  shows "\<epsilon> \<triangleright> Comp M (Extn N x Id) : B"
proof -
  have v: "valid_senv \<epsilon>" and to: "tail_only \<epsilon>" using sdtyping_valid[OF Lam] by simp_all
  obtain \<phi> where \<phi>: "valid_inst \<phi>" and le: "closure (sinst_env \<phi> \<epsilon>) (Ftv_env \<epsilon>) \<preceq>\<^sub>e \<epsilon>"
    by (rule separated_fresh_inst[OF sep v finite_Ftv_env[of \<epsilon>] subset_refl subset_refl])
  have Id: "\<epsilon> \<triangleright> Id : TEnv (sinst_env \<phi> \<epsilon>)" using v to \<phi> by (rule sdtyping.Id)
  have vE: "valid_env (sinst_env \<phi> \<epsilon>)" using v \<phi> by (rule valid_sinst_env)
  have "closure (sinst_env \<phi> \<epsilon>) (Ftv_env \<epsilon>) \<triangleright> Lam x M : A \<rightarrow> B"
    using Lam le by (rule Lemma_3) (simp_all add: vE tail_only_closure)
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
    and xH': "x |\<notin>| edom H'"
    by (auto elim: sdtyping_ExtnE)
  from V have V': "closure (\<lbrace>x : B\<rbrace> H') (Ftv_env \<epsilon>) \<triangleright> Var y : A" by (simp only: H)
  from N V' VarSkip.hyps xH' show ?case by (rule varskip_step)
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
  have cases: "(\<exists>c m t B C. \<epsilon> = SE (fmupd x c m) t \<and> A = B \<rightarrow> C \<and> SE (fmupd x (smono B) m) t \<triangleright> M : C \<and>
        valid_sty c \<and> tail_only (SE (fmupd x c m) t)) \<or>
      (\<exists>m \<rho> \<rho>' B C. \<epsilon> = SE m (TBnd \<rho>) \<and> A = B \<rightarrow> C \<and> SE (fmupd x (smono B) m) (TBnd \<rho>') \<triangleright> M : C \<and>
        x |\<notin>| fmdom m \<and> x |\<notin>| pvar \<rho> \<and> pvar \<rho>' = finsert x (pvar \<rho>) \<and>
        Inr \<rho>' \<notin> Btv_env (SE m (TBnd \<rho>)) \<and> tail_only (SE m (TBnd \<rho>)))"
    using Lam.prems(2) by (elim sdtyping_LamE) auto
  show ?case
    using cases
  proof (elim disjE exE conjE)
    fix c m t B C
    assume \<epsilon>: "\<epsilon> = SE (fmupd x c m) t" and A: "A = B \<rightarrow> C" and M: "SE (fmupd x (smono B) m) t \<triangleright> M : C"
      and c: "valid_sty c" and to: "tail_only (SE (fmupd x c m) t)"
    have "separated (SE (fmupd x c m) t)" using Lam.prems(1) by (simp only: \<epsilon>)
    then have "separated (SE (fmupd x (smono B) m) t)" by (rule separated_Lam)
    then have "SE (fmupd x (smono B) m) t \<triangleright> M' : C" using M by (rule Lam.IH)
    then have "SE (fmupd x c m) t \<triangleright> Lam x M' : B \<rightarrow> C" using c to by (rule sdtyping.Lam)
    then show ?thesis by (simp only: \<epsilon> A)
  next
    fix m \<rho> \<rho>' B C
    assume \<epsilon>: "\<epsilon> = SE m (TBnd \<rho>)" and A: "A = B \<rightarrow> C"
      and M: "SE (fmupd x (smono B) m) (TBnd \<rho>') \<triangleright> M : C" and xm: "x |\<notin>| fmdom m"
      and x\<rho>: "x |\<notin>| pvar \<rho>" and p: "pvar \<rho>' = finsert x (pvar \<rho>)"
      and new: "Inr \<rho>' \<notin> Btv_env (SE m (TBnd \<rho>))" and to: "tail_only (SE m (TBnd \<rho>))"
    have "separated (SE m (TBnd \<rho>))" using Lam.prems(1) by (simp only: \<epsilon>)
    then have "separated (SE (fmupd x (smono B) m) (TBnd \<rho>'))" using new by (rule separated_LamU)
    then have "SE (fmupd x (smono B) m) (TBnd \<rho>') \<triangleright> M' : C" using M by (rule Lam.IH)
    then have "SE m (TBnd \<rho>) \<triangleright> Lam x M' : B \<rightarrow> C" using xm x\<rho> p new to by (rule sdtyping.LamU)
    then show ?thesis by (simp only: \<epsilon> A)
  qed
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

text \<open>The proof of the paper: an instance \<open>A\<close> of \<open>\<A>\<close> with fresh variables for the quantified
  ones (fresh environment type variables with the same prohibited variables, and a fresh tail
  for a quantified tail; note H15) is typed by Lemmas 6, 7, 4 and 5, and then \<open>\<A>\<close> is obtained
  again by rules TypeGen, EnvGen and TailGen (\<open>mltyping_regen\<close>, \<open>mltyping_regen_env\<close> of theory
  \<open>ML_Typing\<close>).  The fresh variables avoid the free variables of \<open>\<Gamma>\<close> and \<open>\<A>\<close>.\<close>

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
    let ?A = "sinst (fresh_inst (Ftv \<sigma> \<union> Ftv_ep \<Gamma>) 0) \<sigma>"
    have "?A \<in> sinsts \<sigma>" by (rule sinst_in_sinsts) simp
    then have "?A \<in> uinsts \<A>" using UGen by simp
    then have "\<Gamma> \<turnstile> M' : ug (smono ?A)" by (rule inst_ty)
    then have "\<Gamma> \<turnstile> M' : ug \<sigma>" by (rule mltyping_regen)
    moreover have "ug \<sigma> = \<A>" using can UGen by (simp add: ug_def)
    ultimately show ?thesis by simp
  next
    case (UEnv \<Gamma>')
    let ?E = "fresh_env_inst (Ftv_ep \<Gamma> \<union> Ftv_ep \<Gamma>') \<Gamma>'"
    have "TEnv ?E \<in> uinsts \<A>" using UEnv fresh_env_inst_epinsts[of _ \<Gamma>'] by auto
    then have "\<Gamma> \<turnstile> M' : ug (smono (TEnv ?E))" by (rule inst_ty)
    then have "\<Gamma> \<turnstile> M' : UEnv (ep_mono ?E)" by (simp only: smono.simps ug_smono_env)
    then have "\<Gamma> \<turnstile> M' : UEnv \<Gamma>'" by (rule mltyping_regen_env)
    then show ?thesis using UEnv by simp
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

text \<open>The two examples of the proof of Theorem 2, and, for part 2 (note H15), a quantified
  environment type variable and a quantified tail.  For the general polytype
  \<open>\<forall>\<alpha>.\<forall>\<beta>.{x : \<alpha> \<rightarrow> \<alpha>}{y : \<beta>}\<rho>\<close> (with the indices 0 and 1 for \<open>\<alpha>\<close> and \<open>\<beta>\<close>) the instance is
  \<open>{x : \<alpha>' \<rightarrow> \<alpha>'}{y : \<beta>'}\<rho>\<close>, and for the environment polytype
  \<open>{x : \<forall>\<alpha>.\<alpha> \<rightarrow> \<alpha>}{y : \<forall>\<alpha>.\<gamma> \<rightarrow> \<alpha>}\<rho>\<close> it is \<open>{x : \<alpha>' \<rightarrow> \<alpha>'}{y : \<gamma> \<rightarrow> \<alpha>''}\<rho>\<close> (note G27): the
  fresh variables are those of \<open>fresh_inst\<close> and \<open>fresh_env_inst\<close>, for \<open>0\<close> and for the bindings of
  \<open>x\<close> and \<open>y\<close> (so \<open>\<alpha>'\<close> and \<open>\<alpha>''\<close> are different when \<open>x \<noteq> y\<close>).  For \<open>{x : \<forall>\<rho>\<^sub>1.{}\<rho>\<^sub>1 \<rightarrow> {}\<rho>\<^sub>1}\<forall>\<rho>\<close> it is \<open>{x : {}\<rho>\<^sub>1' \<rightarrow> {}\<rho>\<^sub>1'}\<rho>'\<close> with fresh
  \<open>\<rho>\<^sub>1'\<close> and \<open>\<rho>'\<close> with the prohibited variables of \<open>\<rho>\<^sub>1\<close> and \<open>\<rho>\<close>.\<close>

lemma example_4_2_inst_gen:
  "sinst (fresh_inst Y 0) (SEnv (SE (fmupd x (SFun (SBnd 0) (SBnd 0)) (fmupd y (SBnd 1) fmempty)) (TFree \<rho>))) =
    TEnv (\<lbrace>x : TVar (fresh_tvar {\<alpha>. Inl \<alpha> \<in> Y} (prod_encode (0, 0))) \<rightarrow>
      TVar (fresh_tvar {\<alpha>. Inl \<alpha> \<in> Y} (prod_encode (0, 0)))\<rbrace>
      \<lbrace>y : TVar (fresh_tvar {\<alpha>. Inl \<alpha> \<in> Y} (prod_encode (0, 1)))\<rbrace> Env fmempty \<rho>)"
  by (simp add: fresh_inst_def fmmap_fmupd)

lemma example_4_2_inst_env:
  "fresh_env_inst Y (\<lblot>x : SFun (SBnd 0) (SBnd 0)\<rblot> \<lblot>y : SFun (SVar \<gamma>) (SBnd 0)\<rblot> EP fmempty (PFree \<rho>)) =
    \<lbrace>x : TVar (fresh_tvar {\<alpha>. Inl \<alpha> \<in> Y} (prod_encode (Suc x, 0))) \<rightarrow>
      TVar (fresh_tvar {\<alpha>. Inl \<alpha> \<in> Y} (prod_encode (Suc x, 0)))\<rbrace>
    \<lbrace>y : TVar \<gamma> \<rightarrow> TVar (fresh_tvar {\<alpha>. Inl \<alpha> \<in> Y} (prod_encode (Suc y, 0)))\<rbrace> Env fmempty \<rho>"
  by (simp add: fresh_env_inst_def fresh_inst_def fmmap_keys_fmupd')

lemma example_4_2_inst_tail:
  "fresh_env_inst Y (\<lblot>x : SFun (SEnv (SE fmempty (TBnd \<rho>\<^sub>1))) (SEnv (SE fmempty (TBnd \<rho>\<^sub>1)))\<rblot> EP fmempty (PAll X)) =
    \<lbrace>x : TEnv (Env fmempty (fresh_ev {\<rho>. Inr \<rho> \<in> Y} (Suc x) \<rho>\<^sub>1)) \<rightarrow>
      TEnv (Env fmempty (fresh_ev {\<rho>. Inr \<rho> \<in> Y} (Suc x) \<rho>\<^sub>1))\<rbrace>
    Env fmempty (fresh_ev {\<rho>. Inr \<rho> \<in> Y} 0 (EVar X 0))"
  and "pvar (fresh_ev {\<rho>. Inr \<rho> \<in> Y} (Suc x) \<rho>\<^sub>1) = pvar \<rho>\<^sub>1"
  and "pvar (fresh_ev {\<rho>. Inr \<rho> \<in> Y} 0 (EVar X 0)) = X"
  by (simp_all add: fresh_env_inst_def fresh_inst_def fmmap_keys_fmupd')

subsection \<open>The reductions of Section 3.3\<close>

text \<open>As in part 1.  The first binding of \<open>x\<close> in \<open>(z/x)\<cdot>(y/x)\<cdot>id\<close> is reached by rule VarRef.\<close>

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

text \<open>The term is not typable, also in part 2: the environment \<open>e\<close> is a \<open>\<lambda>\<close>-bound variable with a
  monotype (in both forms of rule Lam), so its variables of both kinds occur in the context and
  the closure quantifies none of them; then \<open>f f\<close> would need \<open>B \<rightarrow> T = B\<close>.  The proof uses
  Lemma 6 and the inversion of \<open>\<triangleright>\<close>.  Its reduct is typable (theorem \<open>example_3_3\<close> of theory
  \<open>ML_Typing\<close>), so subject expansion fails (\<open>example_3_3_no_subject_expansion\<close> below).

  The induction for \<open>fun_neq_self\<close> is over the mutually recursive types \<open>ty\<close> and \<open>envty\<close>;
  the statement for \<open>envty\<close> is trivial.\<close>

lemma fun_neq_self_aux: "\<forall>B. A \<rightarrow> B \<noteq> A" and "(E::envty) = E"
  by (induction A and E) auto

lemma fun_neq_self: "A \<rightarrow> B \<noteq> A"
  using fun_neq_self_aux(1) by blast

lemma closure_empty: "clos_vars H F = {} \<Longrightarrow> closure H F = smono_env H"
  unfolding closure_def by (rule sclose_map_env_idle) (simp_all add: gen_tmap_def gen_emap_def)

lemma env_arg_body_untypable:
  assumes "SE (fmupd e (smono A) m) t \<triangleright> Comp (App (Var f) (Var f)) (Var e) : T"
  shows False
proof -
  let ?\<epsilon> = "SE (fmupd e (smono A) m) t"
  from assms obtain H where V: "?\<epsilon> \<triangleright> Var e : TEnv H"
    and P: "closure H (Ftv_env ?\<epsilon>) \<triangleright> App (Var f) (Var f) : T"
    by (auto elim: sdtyping_CompE)
  from V obtain \<phi> where v: "valid_senv ?\<epsilon>" and \<phi>: "valid_inst \<phi>"
    and lk: "elookup (sinst_env \<phi> ?\<epsilon>) e = Some (TEnv H)"
    by (auto elim: sdtyping_VarE)
  have "elookup (sinst_env \<phi> ?\<epsilon>) e = Some (sinst \<phi> (smono A))"
    using elookup_sinst_env[OF v \<phi>] by simp
  then have AH: "A = TEnv H" using lk by simp
  have sub: "ftv_env H \<subseteq> Ftv_env ?\<epsilon>"
  proof -
    have "smono A \<in> fmran' (fmupd e (smono A) m)" by (rule fmran'I[of _ e]) simp
    then have "Ftv (smono A) \<subseteq> Ftv_env ?\<epsilon>" by auto
    then show ?thesis using AH by simp
  qed
  have none: "clos_vars H (Ftv_env ?\<epsilon>) = {}"
  proof -
    have False if v: "v \<in> clos_vars H (Ftv_env ?\<epsilon>)" for v
    proof -
      have "v \<in> ftv_env H" using v by (rule clos_vars_ftv)
      with sub have "v \<in> Ftv_env ?\<epsilon>" by blast
      with v show False by (simp add: clos_vars_def)
    qed
    then show ?thesis by blast
  qed
  have P': "smono_env H \<triangleright> App (Var f) (Var f) : T" using P by (simp only: closure_empty[OF none])
  then obtain B where F1: "smono_env H \<triangleright> Var f : B \<rightarrow> T" and F2: "smono_env H \<triangleright> Var f : B"
    by (auto elim: sdtyping_AppE)
  have lkf: "elookup H f = Some C" if C: "smono_env H \<triangleright> Var f : C" for C
    using C by (auto elim: sdtyping_VarE)
  from lkf[OF F1] lkf[OF F2] have "B \<rightarrow> T = B" by simp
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
  then obtain m t B where "SE (fmupd e (smono B) m) t \<triangleright> Comp (App (Var f) (Var f)) (Var e) : T"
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

text \<open>Formalization only, as in part 1 (note H14: without separation the lemma fails).
  \<open>\<epsilon> = \<forall>\<alpha>.{z : \<delta>}{f : \<alpha> \<rightarrow> \<alpha>}{g : \<alpha> \<rightarrow> \<alpha>}\<rho>\<close> types the redex \<open>(\<lambda>z. f f) g\<close> of rule Beta2 with
  \<open>\<gamma> \<rightarrow> \<gamma>\<close>, since \<open>f\<close> is used at two instances of the shared variable.  The reduct
  \<open>(f f) \<circ> ((g/z)\<cdot>id)\<close> has no type: rule Id gives \<open>f\<close> and \<open>g\<close> one type \<open>B\<close>, the closure
  quantifies none of its variables, since each of them occurs in the bindings of both \<open>f\<close> and
  \<open>g\<close>, and then \<open>f f\<close> would need \<open>B \<rightarrow> T = B\<close>.  The reduct is typable under \<open>dist(\<epsilon>)\<close> in \<open>\<turnstile>\<close>
  (Lemma 4 and Theorem 2) and under \<open>collect(dist(\<epsilon>))\<close> in \<open>\<triangleright>\<close> (Lemma 6), so for this \<open>\<epsilon>\<close> the
  converse of Lemma 4 fails as well.  The contexts \<open>collect(\<Gamma>)\<close> of Lemma 7 in the paper are
  separated (\<open>Lemma_7\<close>).\<close>

definition eps_shared :: "var \<Rightarrow> var \<Rightarrow> var \<Rightarrow> tvar \<Rightarrow> evar \<Rightarrow> senv" where
  "eps_shared f g z \<delta> \<rho> = SE (fmupd z (SVar \<delta>) (fmupd f (SFun (SBnd 0) (SBnd 0))
     (fmupd g (SFun (SBnd 0) (SBnd 0)) fmempty))) (TFree \<rho>)"

lemma sd_Var':
  "fmlookup m x = Some \<sigma> \<Longrightarrow> valid_senv (SE m (TFree \<rho>)) \<Longrightarrow> valid_ty B \<Longrightarrow> T = sinst (tsingle 0 B) \<sigma> \<Longrightarrow>
    SE m (TFree \<rho>) \<triangleright> Var x : T"
  by (rule sdtyping.Var[where \<phi> = "tsingle 0 B"]) (simp_all add: valid_inst_tsingle)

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
  let ?c = "SE (fmupd z (smono ?A) ?m0) (TFree \<rho>)"
  have vc: "valid_senv ?c" using pvs by auto
  have lkf: "fmlookup (fmupd z (smono ?A) ?m0) f = Some (SFun (SBnd 0) (SBnd 0))" using neq by simp
  have f1: "?c \<triangleright> Var f : (TVar \<gamma> \<rightarrow> TVar \<gamma>) \<rightarrow> (TVar \<gamma> \<rightarrow> TVar \<gamma>)"
    using lkf vc by (rule sd_Var'[where B = "TVar \<gamma> \<rightarrow> TVar \<gamma>"]) (simp_all add: tsingle_def)
  have f2: "?c \<triangleright> Var f : TVar \<gamma> \<rightarrow> TVar \<gamma>"
    using lkf vc by (rule sd_Var'[where B = "TVar \<gamma>"]) (simp_all add: tsingle_def)
  have body: "?c \<triangleright> App (Var f) (Var f) : TVar \<gamma> \<rightarrow> TVar \<gamma>"
    using f1 f2 by (rule sdtyping.App)
  have lam: "SE (fmupd z (SVar \<delta>) ?m0) (TFree \<rho>) \<triangleright> Lam z (App (Var f) (Var f)) : ?A \<rightarrow> (TVar \<gamma> \<rightarrow> TVar \<gamma>)"
    using body by (rule sdtyping.Lam) simp_all
  have ve: "valid_senv (SE (fmupd z (SVar \<delta>) ?m0) (TFree \<rho>))" using pvs by auto
  have lkg: "fmlookup (fmupd z (SVar \<delta>) ?m0) g = Some (SFun (SBnd 0) (SBnd 0))" using neq by simp
  have arg: "SE (fmupd z (SVar \<delta>) ?m0) (TFree \<rho>) \<triangleright> Var g : ?A"
    using lkg ve by (rule sd_Var'[where B = "TVar \<beta>"]) (simp_all add: tsingle_def)
  from lam arg have "SE (fmupd z (SVar \<delta>) ?m0) (TFree \<rho>) \<triangleright> App (Lam z (App (Var f) (Var f))) (Var g) :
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
  from idt obtain \<phi> where hh: "\<lbrace>z : C\<rbrace> H' = sinst_env \<phi> ?\<epsilon>"
    by (auto elim: sdtyping_IdE)
  have hh': "\<lbrace>z : C\<rbrace> H' = Env (fmmap (sinst \<phi>) ?m) \<rho>"
    using hh by (simp add: eps_shared_def)
  let ?B0 = "fst \<phi> 0 \<rightarrow> fst \<phi> 0"
  have lk: "elookup H y = Some ?B0" if y: "y = f \<or> y = g" for y
  proof -
    have yz: "y \<noteq> z" using y neq by auto
    have "elookup (\<lbrace>z : C\<rbrace> H') y = elookup (Env (fmmap (sinst \<phi>) ?m) \<rho>) y" using hh' by simp
    then have "elookup H' y = Some ?B0"
      using yz y neq by auto
    then show ?thesis using H yz by simp
  qed
  have vH: "valid_env H" using sdtyping_valid[OF N] by simp
  let ?F = "Ftv_env ?\<epsilon>"
  have noQ: "v \<notin> clos_vars H ?F" if v: "v \<in> ftv ?B0" for v
  proof
    assume "v \<in> clos_vars H ?F"
    then have op: "one_place H v" by (simp add: clos_vars_def)
    have lf: "elookup H f = Some ?B0" using lk by blast
    have lg: "elookup H g = Some ?B0" using lk by blast
    show False
    proof (cases "v = Inr (erow H)")
      case True
      with op have "\<forall>x A. elookup H x = Some A \<longrightarrow> v \<notin> ftv A" by (simp add: one_place_def)
      with lf v show False by blast
    next
      case False
      with op have "\<exists>!y. \<exists>B. elookup H y = Some B \<and> v \<in> ftv B" by (simp add: one_place_def)
      with lf lg v neq show False by blast
    qed
  qed
  have var_cl: "B = ?B0" if Vy: "closure H ?F \<triangleright> Var f : B" for B
  proof -
    obtain \<psi> where \<psi>: "valid_inst \<psi>" and lkB: "elookup (esubst (srestrict \<psi> (clos_vars H ?F)) H) f = Some B"
      by (rule closure_Var_inv[OF Vy])
    let ?\<theta> = "srestrict \<psi> (clos_vars H ?F)"
    have \<theta>: "valid_subst ?\<theta>" using \<psi> by (rule valid_subst_srestrict_inst) simp
    have "elookup (esubst ?\<theta> H) f = Some (tsubst ?\<theta> ?B0)"
      using \<theta> vH lk[of f] by (intro elookup_esubst_valid) simp_all
    moreover have "tsubst ?\<theta> ?B0 = ?B0"
      using noQ by (intro tsubst_idle) (auto simp: sdom_srestrict)
    ultimately show ?thesis using lkB by simp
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
  assume sep: "separated (eps_shared f g z \<delta> \<rho>)"
  have S: "\<forall>x y \<sigma> \<tau>. fmlookup ?m x = Some \<sigma> \<longrightarrow> fmlookup ?m y = Some \<tau> \<longrightarrow> x \<noteq> y \<longrightarrow>
      Btv \<sigma> \<inter> Btv \<tau> = {}"
    using sep unfolding eps_shared_def separated.simps by (elim conjE)
  have "fmlookup ?m f = Some (SFun (SBnd 0) (SBnd 0))" and "fmlookup ?m g = Some (SFun (SBnd 0) (SBnd 0))"
    using neq by simp_all
  with S neq have "Btv (SFun (SBnd 0) (SBnd 0)) \<inter> Btv (SFun (SBnd 0) (SBnd 0)) = {}" by blast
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
  from Lemma_7_fails_unseparated[where \<delta> = 0 and \<gamma> = 0, OF d p] show ?thesis by blast
qed

end
