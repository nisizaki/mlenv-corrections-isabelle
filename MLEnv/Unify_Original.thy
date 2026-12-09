theory Unify_Original
  imports Unify
begin

section \<open>Without the condition "not solved" of EtypeEtype2, unification does not terminate
  (note G45)\<close>

text \<open>
  Formalization only.  Rule EtypeEtype2 of the Appendix (Definition 28) lacks the side condition
  "not solved in \<open>\<E> \<union> {e}\<close>" that rules TvarType and EvarEtype have (note G45 of
  \<^verbatim>\<open>md/appendix-revised.md\<close>).  Without it, the transformation does not terminate, and Theorem 3
  would be false: from \<open>{\<rho> \<overset>?= \<rho>'}\<close> with \<open>PVar(\<rho>) = PVar(\<rho>') = \<emptyset>\<close>, the rule can always be
  applied to an equation between two different bare environment type variables, and it produces
  such an equation again.  The definitions and proofs below are those of the previous
  formalization (theory \<^verbatim>\<open>Inference_Original_Errors\<close> of the repository
  \<^verbatim>\<open>lambdaenv-isabelle-tracked\<close>, whose theory \<^verbatim>\<open>Unification\<close> is the one of the base session
  used here), ported without change; only the texts are adapted, and the abbreviation \<open>ev\<close> is
  copied from the theory \<^verbatim>\<open>Inference_Examples\<close> there.
\<close>

abbreviation ev :: "evar \<Rightarrow> ty" where "ev \<rho> \<equiv> TEnv (Env fmempty \<rho>)"

text \<open>\<open>etype2_orig\<close> is rule EtypeEtype2 without the side condition "not solved".  Its other
  conditions are those of the revised rule (the condition \<open>etype2_cond\<close> and the split of the
  sides, note G45); on the equations between environment types without bindings used below, they
  agree with the printed ones.  \<open>utr_orig\<close> is the transformation with \<open>etype2_orig\<close> in place of
  the revised rule (the revised rule is a special case).  The transformation \<open>\<Rrightarrow>\<^sub>u\<close> of the base
  session is the one of the Appendix as revised (notes G41--G47).\<close>

inductive etype2_orig :: "teqs \<times> (tvar + evar) fset \<Rightarrow> teqs \<times> (tvar + evar) fset \<Rightarrow> bool" where
  "e = Upair (TEnv (Env m \<rho>)) (TEnv (Env m' \<rho>')) \<Longrightarrow> e |\<notin>| \<E> \<Longrightarrow> \<rho> \<noteq> \<rho>' \<Longrightarrow> Inr \<rho>'' |\<notin>| V \<Longrightarrow>
    pvar \<rho>'' = pvar \<rho> |\<union>| pvar \<rho>' \<Longrightarrow> etype2_cond m \<rho> m' \<rho>' \<Longrightarrow>
    etype2_orig (finsert e \<E>, V)
      (eqs_subst (etype2_subst m \<rho> m' \<rho>' \<rho>'') \<E> |\<union>| etype2_eqs m \<rho> m' \<rho>' \<rho>'', finsert (Inr \<rho>'') V)"

definition utr_orig :: "teqs \<times> (tvar + evar) fset \<Rightarrow> teqs \<times> (tvar + evar) fset \<Rightarrow> bool" where
  "utr_orig S S' \<longleftrightarrow> S \<Rrightarrow>\<^sub>u S' \<or> etype2_orig S S'"

lemma not_SN_at_if_invariant:
  assumes "I a" and step: "\<And>x. I x \<Longrightarrow> \<exists>y. R x y \<and> I y"
  shows "\<not> SN_at R a"
proof
  assume sn: "SN_at R a"
  define f where "f = rec_nat a (\<lambda>_ x. SOME y. R x y \<and> I y)"
  have f0: "f 0 = a"
    by (simp add: f_def)
  have fS: "f (Suc n) = (SOME y. R (f n) y \<and> I y)" for n
    by (simp add: f_def)
  have I: "I (f n)" for n
  proof (induction n)
    case 0
    then show ?case
      using assms(1) by (simp add: f0)
  next
    case (Suc n)
    have "R (f n) (f (Suc n)) \<and> I (f (Suc n))"
      unfolding fS using step[OF Suc.IH] by (rule someI_ex)
    then show ?case
      by (rule conjunct2)
  qed
  have R: "R (f n) (f (Suc n))" for n
  proof -
    have "R (f n) (f (Suc n)) \<and> I (f (Suc n))"
      unfolding fS using step[OF I[of n]] by (rule someI_ex)
    then show ?thesis
      by (rule conjunct1)
  qed
  have "\<exists>f. f 0 = a \<and> (\<forall>i. R (f i) (f (Suc i)))"
    using f0 R by blast
  then show False
    using SN_at_no_chain[OF sn] by blast
qed

text \<open>
  From \<open>{\<rho> \<overset>?= \<rho>'}\<close> with \<open>PVar(\<rho>) = PVar(\<rho>') = \<emptyset>\<close> the original rule can always be applied to an
  equation between two different bare environment type variables, and it produces such an
  equation again.  The set is solved, and it is unifiable by \<open>[\<rho> \<mapsto> \<rho>']\<close>; the revised rules
  stop at once.
\<close>

theorem original_etype2_not_SN:
  assumes "\<rho> \<noteq> \<rho>'" and "pvar \<rho> = {||}" and "pvar \<rho>' = {||}"
  shows "\<not> SN_at utr_orig ({|Upair (TEnv (Env fmempty \<rho>)) (TEnv (Env fmempty \<rho>'))|}, V)"
proof (rule not_SN_at_if_invariant[where I = "\<lambda>S. \<exists>\<sigma> \<sigma>'. \<sigma> \<noteq> \<sigma>' \<and> pvar \<sigma> = {||} \<and> pvar \<sigma>' = {||} \<and>
    Upair (TEnv (Env fmempty \<sigma>)) (TEnv (Env fmempty \<sigma>')) |\<in>| fst S"])
  show "\<exists>\<sigma> \<sigma>'. \<sigma> \<noteq> \<sigma>' \<and> pvar \<sigma> = {||} \<and> pvar \<sigma>' = {||} \<and>
      Upair (TEnv (Env fmempty \<sigma>)) (TEnv (Env fmempty \<sigma>')) |\<in>|
        fst ({|Upair (TEnv (Env fmempty \<rho>)) (TEnv (Env fmempty \<rho>'))|}, V)"
    using assms by auto
next
  fix S :: "teqs \<times> (tvar + evar) fset"
  assume "\<exists>\<sigma> \<sigma>'. \<sigma> \<noteq> \<sigma>' \<and> pvar \<sigma> = {||} \<and> pvar \<sigma>' = {||} \<and>
      Upair (TEnv (Env fmempty \<sigma>)) (TEnv (Env fmempty \<sigma>')) |\<in>| fst S"
  then obtain \<sigma> \<sigma>' where neq: "\<sigma> \<noteq> \<sigma>'" and p: "pvar \<sigma> = {||}" "pvar \<sigma>' = {||}"
    and mem: "Upair (TEnv (Env fmempty \<sigma>)) (TEnv (Env fmempty \<sigma>')) |\<in>| fst S"
    by blast
  obtain \<E> W where S: "S = (\<E>, W)"
    by (cases S)
  let ?e = "Upair (TEnv (Env fmempty \<sigma>)) (TEnv (Env fmempty \<sigma>'))"
  obtain \<sigma>'' where f: "Inr \<sigma>'' |\<notin>| finsert (Inr \<sigma>) W" and p'': "pvar \<sigma>'' = {||}"
    using fresh_evar by blast
  have cond: "etype2_cond fmempty \<sigma> fmempty \<sigma>'"
    by (simp add: etype2_cond_def bdiff_def)
  let ?S' = "(eqs_subst (etype2_subst fmempty \<sigma> fmempty \<sigma>' \<sigma>'') (\<E> |-| {|?e|}) |\<union>|
    etype2_eqs fmempty \<sigma> fmempty \<sigma>' \<sigma>'', finsert (Inr \<sigma>'') W)"
  have "etype2_orig (finsert ?e (\<E> |-| {|?e|}), W) ?S'"
    using neq f p p'' cond by (intro etype2_orig.intros[OF refl]) auto
  moreover have "finsert ?e (\<E> |-| {|?e|}) = \<E>"
    using mem S by (simp add: finsert_absorb)
  ultimately have "utr_orig S ?S'"
    using S by (simp add: utr_orig_def)
  moreover have "Upair (TEnv (Env fmempty \<sigma>)) (TEnv (Env fmempty \<sigma>'')) |\<in>| fst ?S'"
    by (simp add: etype2_eqs_def bdiff_def)
  moreover have "\<sigma> \<noteq> \<sigma>''"
    using f by auto
  ultimately show "\<exists>y. utr_orig S y \<and> (\<exists>\<sigma> \<sigma>'. \<sigma> \<noteq> \<sigma>' \<and> pvar \<sigma> = {||} \<and> pvar \<sigma>' = {||} \<and>
      Upair (TEnv (Env fmempty \<sigma>)) (TEnv (Env fmempty \<sigma>')) |\<in>| fst y)"
    using p p'' by blast
qed

lemma revised_stops:
  assumes "\<rho> \<noteq> \<rho>'" and "pvar \<rho> = {||}"
  shows "solved {|Upair (TEnv (Env fmempty \<rho>)) (TEnv (Env fmempty \<rho>'))|}"
    and "normal (\<Rrightarrow>\<^sub>u) ({|Upair (TEnv (Env fmempty \<rho>)) (TEnv (Env fmempty \<rho>'))|}, V)"
    and "unifier (esingle \<rho> (Env fmempty \<rho>')) {|Upair (TEnv (Env fmempty \<rho>)) (TEnv (Env fmempty \<rho>'))|}"
proof -
  let ?E = "{|Upair (TEnv (Env fmempty \<rho>)) (TEnv (Env fmempty \<rho>'))|}"
  have si: "solved_in ?E (Inr \<rho>) (TEnv (Env fmempty \<rho>'))"
    using assms by (simp add: solved_in_def valid_vsubst_Inr valid_esingle_iff)
  show sv: "solved ?E"
    unfolding solved_def eq_solved_def
  proof (intro allI impI)
    fix e
    assume "e |\<in>| ?E"
    then have "e = Upair (var_ty (Inr \<rho>)) (TEnv (Env fmempty \<rho>'))"
      by simp
    then show "\<exists>v T. e = Upair (var_ty v) T \<and> solved_in ?E v T"
      using si by blast
  qed
  show "normal (\<Rrightarrow>\<^sub>u) (?E, V)"
    using sv by (rule solved_normal)
  show "unifier (esingle \<rho> (Env fmempty \<rho>')) ?E"
    using assms by (simp add: valid_esingle_iff)
qed

text \<open>The first two steps of the infinite sequence of note G45:
  \<open>{\<rho> \<overset>?= \<rho>\<^sub>1, \<rho>' \<overset>?= \<rho>\<^sub>1}\<close> and \<open>{\<rho>' \<overset>?= \<rho>\<^sub>2, \<rho> \<overset>?= \<rho>\<^sub>2, \<rho>\<^sub>1 \<overset>?= \<rho>\<^sub>2}\<close>.\<close>

lemma original_etype2_first_steps:
  defines "\<rho> \<equiv> EVar {||} 0" and "\<rho>' \<equiv> EVar {||} 1" and "\<rho>\<^sub>1 \<equiv> EVar {||} 2" and "\<rho>\<^sub>2 \<equiv> EVar {||} 3"
  shows "utr_orig ({|Upair (ev \<rho>) (ev \<rho>')|}, {|Inr \<rho>, Inr \<rho>'|})
      ({|Upair (ev \<rho>) (ev \<rho>\<^sub>1), Upair (ev \<rho>') (ev \<rho>\<^sub>1)|}, {|Inr \<rho>\<^sub>1, Inr \<rho>, Inr \<rho>'|})"
    and "utr_orig ({|Upair (ev \<rho>) (ev \<rho>\<^sub>1), Upair (ev \<rho>') (ev \<rho>\<^sub>1)|}, {|Inr \<rho>\<^sub>1, Inr \<rho>, Inr \<rho>'|})
      ({|Upair (ev \<rho>') (ev \<rho>\<^sub>2), Upair (ev \<rho>) (ev \<rho>\<^sub>2), Upair (ev \<rho>\<^sub>1) (ev \<rho>\<^sub>2)|},
       {|Inr \<rho>\<^sub>2, Inr \<rho>\<^sub>1, Inr \<rho>, Inr \<rho>'|})"
proof -
  have cond: "etype2_cond fmempty \<sigma> fmempty \<sigma>'" for \<sigma> \<sigma>'
    by (simp add: etype2_cond_def bdiff_def)
  have "etype2_orig (finsert (Upair (ev \<rho>) (ev \<rho>')) {||}, {|Inr \<rho>, Inr \<rho>'|})
      (eqs_subst (etype2_subst fmempty \<rho> fmempty \<rho>' \<rho>\<^sub>1) {||} |\<union>| etype2_eqs fmempty \<rho> fmempty \<rho>' \<rho>\<^sub>1,
       finsert (Inr \<rho>\<^sub>1) {|Inr \<rho>, Inr \<rho>'|})"
    using cond by (intro etype2_orig.intros[OF refl]) (simp_all add: \<rho>_def \<rho>'_def \<rho>\<^sub>1_def)
  moreover have "eqs_subst (etype2_subst fmempty \<rho> fmempty \<rho>' \<rho>\<^sub>1) {||} |\<union>| etype2_eqs fmempty \<rho> fmempty \<rho>' \<rho>\<^sub>1
      = {|Upair (ev \<rho>) (ev \<rho>\<^sub>1), Upair (ev \<rho>') (ev \<rho>\<^sub>1)|}"
    by (simp add: etype2_eqs_def bdiff_def pair_eqs_def)
  ultimately show "utr_orig ({|Upair (ev \<rho>) (ev \<rho>')|}, {|Inr \<rho>, Inr \<rho>'|})
      ({|Upair (ev \<rho>) (ev \<rho>\<^sub>1), Upair (ev \<rho>') (ev \<rho>\<^sub>1)|}, {|Inr \<rho>\<^sub>1, Inr \<rho>, Inr \<rho>'|})"
    by (simp add: utr_orig_def)
  have "etype2_orig (finsert (Upair (ev \<rho>) (ev \<rho>\<^sub>1)) {|Upair (ev \<rho>') (ev \<rho>\<^sub>1)|}, {|Inr \<rho>\<^sub>1, Inr \<rho>, Inr \<rho>'|})
      (eqs_subst (etype2_subst fmempty \<rho> fmempty \<rho>\<^sub>1 \<rho>\<^sub>2) {|Upair (ev \<rho>') (ev \<rho>\<^sub>1)|} |\<union>|
        etype2_eqs fmempty \<rho> fmempty \<rho>\<^sub>1 \<rho>\<^sub>2,
       finsert (Inr \<rho>\<^sub>2) {|Inr \<rho>\<^sub>1, Inr \<rho>, Inr \<rho>'|})"
    using cond by (intro etype2_orig.intros[OF refl]) (simp_all add: \<rho>_def \<rho>'_def \<rho>\<^sub>1_def \<rho>\<^sub>2_def)
  moreover have "eqs_subst (etype2_subst fmempty \<rho> fmempty \<rho>\<^sub>1 \<rho>\<^sub>2) {|Upair (ev \<rho>') (ev \<rho>\<^sub>1)|} |\<union>|
      etype2_eqs fmempty \<rho> fmempty \<rho>\<^sub>1 \<rho>\<^sub>2 = {|Upair (ev \<rho>') (ev \<rho>\<^sub>2), Upair (ev \<rho>) (ev \<rho>\<^sub>2), Upair (ev \<rho>\<^sub>1) (ev \<rho>\<^sub>2)|}"
    by (simp add: etype2_eqs_def bdiff_def pair_eqs_def etype2_subst_apply \<rho>_def \<rho>'_def \<rho>\<^sub>1_def \<rho>\<^sub>2_def
        finsert_commute)
  ultimately show "utr_orig ({|Upair (ev \<rho>) (ev \<rho>\<^sub>1), Upair (ev \<rho>') (ev \<rho>\<^sub>1)|}, {|Inr \<rho>\<^sub>1, Inr \<rho>, Inr \<rho>'|})
      ({|Upair (ev \<rho>') (ev \<rho>\<^sub>2), Upair (ev \<rho>) (ev \<rho>\<^sub>2), Upair (ev \<rho>\<^sub>1) (ev \<rho>\<^sub>2)|},
       {|Inr \<rho>\<^sub>2, Inr \<rho>\<^sub>1, Inr \<rho>, Inr \<rho>'|})"
    by (simp add: utr_orig_def)
qed

end
