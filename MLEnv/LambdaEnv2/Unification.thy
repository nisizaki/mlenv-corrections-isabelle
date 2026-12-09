theory Unification
  imports Type_Subst "HOL-Library.Uprod" ARS_SN
begin

section \<open>Unification on types (Section 6.3)\<close>

text \<open>
  Definitions 5.6--5.10 and 5.17, Lemmas 5.10.1, 5.11--5.13, 5.15, 5.16, 5.18 and 5.19,
  Corollary 5.14 and Theorem 5.20 of \<^verbatim>\<open>md-restructured/6-3-revised.md\<close>.
\<close>

subsection \<open>Substitutions for one variable, as functions\<close>

text \<open>\<open>erow_esubst\<close> is not a simplification rule in this theory.  Otherwise the simplifier can
  rewrite \<open>Env (ebinds (esubst \<theta> E)) (erow (esubst \<theta> E))\<close> into a term to which
  \<open>Env_ebinds_erow\<close> no longer applies.\<close>

declare erow_esubst [simp del]

lemma valid_env_fmempty [simp]: "valid_env (Env fmempty \<sigma>)"
  by simp

lemma fst_tsingle [simp]: "fst (tsingle \<alpha> A) \<beta> = (if \<beta> = \<alpha> then A else TVar \<beta>)"
  and snd_tsingle [simp]: "snd (tsingle \<alpha> A) \<sigma> = Env fmempty \<sigma>"
  and fst_esingle [simp]: "fst (esingle \<rho> E) \<beta> = TVar \<beta>"
  and snd_esingle [simp]: "snd (esingle \<rho> E) \<sigma> = (if \<sigma> = \<rho> then E else Env fmempty \<sigma>)"
  by (simp_all add: tsingle_def esingle_def)

lemma vimg_tsingle: "vimg (tsingle \<alpha> A) v = (if v = Inl \<alpha> then A else var_ty v)"
  by (cases v) simp_all

lemma vimg_esingle: "vimg (esingle \<rho> E) v = (if v = Inr \<rho> then TEnv E else var_ty v)"
  by (cases v) simp_all

lemma var_ty_eq_TEnv: "var_ty v = TEnv (Env m \<sigma>) \<longleftrightarrow> v = Inr \<sigma> \<and> m = fmempty"
  by (cases v) auto

subsection \<open>Definition 5.6: unifiers and type equations\<close>

text \<open>
  A type equation \<open>A \<overset>?= B\<close> is an unordered pair \<open>Upair A B\<close> of types, and a set of type
  equations is a finite set of them (decision 1 of \<^verbatim>\<open>PLAN.md\<close>, 11.2).  That its types are
  valid in the sense of Definition 2.1 is the predicate \<open>valid_eqs\<close>.  The transformation
  preserves it (Lemma 5.10.1), and the lemmas below assume it where it is needed.
\<close>

type_synonym teq = "ty uprod"
type_synonym teqs = "ty uprod fset"

definition unifies :: "subst \<Rightarrow> teq \<Rightarrow> bool" where
  "unifies \<theta> e \<longleftrightarrow> (\<forall>A \<in> set_uprod e. \<forall>B \<in> set_uprod e. tsubst \<theta> A = tsubst \<theta> B)"

lemma unifies_Upair [simp]: "unifies \<theta> (Upair A B) \<longleftrightarrow> tsubst \<theta> A = tsubst \<theta> B"
  by (auto simp: unifies_def)

text \<open>\<open>unifier \<theta> \<E>\<close>: the (valid) substitution \<open>\<theta>\<close> unifies every equation of \<open>\<E>\<close>.  A unifier
  of \<open>A\<close> and \<open>B\<close> is a unifier of \<open>{|Upair A B|}\<close>.  \<open>\<U> \<E>\<close> is the set \<open>\<U>(\<E>)\<close>.\<close>

definition unifier :: "subst \<Rightarrow> teqs \<Rightarrow> bool" where
  "unifier \<theta> \<E> \<longleftrightarrow> valid_subst \<theta> \<and> (\<forall>e. e |\<in>| \<E> \<longrightarrow> unifies \<theta> e)"

definition unifiers :: "teqs \<Rightarrow> subst set" ("\<U>") where
  "\<U> \<E> = {\<theta>. unifier \<theta> \<E>}"

definition eq_vars :: "teq \<Rightarrow> (tvar + evar) set" where
  "eq_vars e = (\<Union>A \<in> set_uprod e. ftv A)"

definition eqs_vars :: "teqs \<Rightarrow> (tvar + evar) set" where
  "eqs_vars \<E> = (\<Union>e \<in> fset \<E>. eq_vars e)"

definition valid_eq :: "teq \<Rightarrow> bool" where
  "valid_eq e \<longleftrightarrow> (\<forall>A \<in> set_uprod e. valid_ty A)"

definition valid_eqs :: "teqs \<Rightarrow> bool" where
  "valid_eqs \<E> \<longleftrightarrow> (\<forall>e. e |\<in>| \<E> \<longrightarrow> valid_eq e)"

definition eq_subst :: "subst \<Rightarrow> teq \<Rightarrow> teq" where
  "eq_subst \<theta> e = map_uprod (tsubst \<theta>) e"

definition eqs_subst :: "subst \<Rightarrow> teqs \<Rightarrow> teqs" where
  "eqs_subst \<theta> \<E> = eq_subst \<theta> |`| \<E>"

lemmas Definition_5_6 = unifies_def unifier_def unifiers_def

lemma eq_vars_Upair [simp]: "eq_vars (Upair A B) = ftv A \<union> ftv B"
  by (simp add: eq_vars_def)

lemma valid_eq_Upair [simp]: "valid_eq (Upair A B) \<longleftrightarrow> valid_ty A \<and> valid_ty B"
  by (simp add: valid_eq_def)

lemma eq_subst_Upair [simp]: "eq_subst \<theta> (Upair A B) = Upair (tsubst \<theta> A) (tsubst \<theta> B)"
  by (simp add: eq_subst_def)

lemma eqs_vars_fempty [simp]: "eqs_vars {||} = {}"
  by (simp add: eqs_vars_def)

lemma eqs_vars_finsert [simp]: "eqs_vars (finsert e \<E>) = eq_vars e \<union> eqs_vars \<E>"
  by (simp add: eqs_vars_def)

lemma eqs_vars_funion [simp]: "eqs_vars (\<E> |\<union>| \<E>') = eqs_vars \<E> \<union> eqs_vars \<E>'"
  by (simp add: eqs_vars_def)

lemma eqs_varsI: "e |\<in>| \<E> \<Longrightarrow> v \<in> eq_vars e \<Longrightarrow> v \<in> eqs_vars \<E>"
  by (auto simp: eqs_vars_def)

lemma eqs_varsE:
  assumes "v \<in> eqs_vars \<E>"
  obtains e where "e |\<in>| \<E>" and "v \<in> eq_vars e"
  using assms by (auto simp: eqs_vars_def)

lemma eqs_vars_mono: "\<E> |\<subseteq>| \<E>' \<Longrightarrow> eqs_vars \<E> \<subseteq> eqs_vars \<E>'"
  by (auto simp: eqs_vars_def)

lemma valid_eqs_fempty [simp]: "valid_eqs {||}"
  by (simp add: valid_eqs_def)

lemma valid_eqs_finsert [simp]: "valid_eqs (finsert e \<E>) \<longleftrightarrow> valid_eq e \<and> valid_eqs \<E>"
  by (auto simp: valid_eqs_def)

lemma valid_eqs_funion [simp]: "valid_eqs (\<E> |\<union>| \<E>') \<longleftrightarrow> valid_eqs \<E> \<and> valid_eqs \<E>'"
  by (auto simp: valid_eqs_def)

lemma valid_eqsD: "valid_eqs \<E> \<Longrightarrow> e |\<in>| \<E> \<Longrightarrow> valid_eq e"
  by (simp add: valid_eqs_def)

lemma valid_eqs_mono: "valid_eqs \<E>' \<Longrightarrow> \<E> |\<subseteq>| \<E>' \<Longrightarrow> valid_eqs \<E>"
  by (auto simp: valid_eqs_def)

lemma unifier_fempty [simp]: "unifier \<theta> {||} \<longleftrightarrow> valid_subst \<theta>"
  by (simp add: unifier_def)

lemma unifier_finsert [simp]: "unifier \<theta> (finsert e \<E>) \<longleftrightarrow> unifies \<theta> e \<and> unifier \<theta> \<E>"
  by (auto simp: unifier_def)

lemma unifier_funion [simp]: "unifier \<theta> (\<E> |\<union>| \<E>') \<longleftrightarrow> unifier \<theta> \<E> \<and> unifier \<theta> \<E>'"
  by (auto simp: unifier_def)

lemma unifier_mono: "unifier \<theta> \<E>' \<Longrightarrow> \<E> |\<subseteq>| \<E>' \<Longrightarrow> unifier \<theta> \<E>"
  by (auto simp: unifier_def)

lemma unifierD: "unifier \<theta> \<E> \<Longrightarrow> e |\<in>| \<E> \<Longrightarrow> unifies \<theta> e"
  by (simp add: unifier_def)

lemma unifier_valid: "unifier \<theta> \<E> \<Longrightarrow> valid_subst \<theta>"
  by (simp add: unifier_def)

lemma eqs_subst_fempty [simp]: "eqs_subst \<theta> {||} = {||}"
  by (simp add: eqs_subst_def)

lemma eqs_subst_finsert [simp]: "eqs_subst \<theta> (finsert e \<E>) = finsert (eq_subst \<theta> e) (eqs_subst \<theta> \<E>)"
  by (simp add: eqs_subst_def)

lemma eqs_subst_funion [simp]: "eqs_subst \<theta> (\<E> |\<union>| \<E>') = eqs_subst \<theta> \<E> |\<union>| eqs_subst \<theta> \<E>'"
  by (simp add: eqs_subst_def fimage_funion)

lemma fmember_eqs_subst: "e' |\<in>| eqs_subst \<theta> \<E> \<longleftrightarrow> (\<exists>e. e |\<in>| \<E> \<and> e' = eq_subst \<theta> e)"
  by (auto simp: eqs_subst_def)

lemma unifies_eq_subst: "unifies \<tau> (eq_subst \<theta> e) \<longleftrightarrow> unifies (\<theta> \<circ>\<^sub>s \<tau>) e"
  by (cases e) (simp add: tsubst_scomp)

lemma unifier_eqs_subst:
  "valid_subst \<tau> \<Longrightarrow> unifier \<tau> (eqs_subst \<theta> \<E>) \<longleftrightarrow> (\<forall>e. e |\<in>| \<E> \<longrightarrow> unifies (\<theta> \<circ>\<^sub>s \<tau>) e)"
  by (auto simp: unifier_def fmember_eqs_subst unifies_eq_subst)

lemma finite_ftv: "finite (ftv A)" and finite_ftv_env: "finite (ftv_env E)"
proof (induction A and E)
  case (Env m \<rho>)
  have "(\<Union> (fset (fmran (fmmap ftv m)))) = (\<Union>A \<in> fmran' m. ftv A)"
    by (simp flip: fmran'_alt_def)
  moreover have "finite (fmran' m)"
    by (simp add: fmran'_alt_def)
  ultimately show ?case
    using Env.IH by simp
qed simp_all

lemma finite_eq_vars [simp]: "finite (eq_vars e)"
  by (cases e) (simp add: finite_ftv)

lemma finite_eqs_vars [simp]: "finite (eqs_vars \<E>)"
  by (simp add: eqs_vars_def)

lemma eq_vars_eq_subst: "eq_vars (eq_subst \<theta> e) \<subseteq> (\<Union>v \<in> eq_vars e. ftv (vimg \<theta> v))"
  using ftv_tsubst by (cases e) fastforce

lemma eqs_vars_eqs_subst: "eqs_vars (eqs_subst \<theta> \<E>) \<subseteq> (\<Union>v \<in> eqs_vars \<E>. ftv (vimg \<theta> v))"
proof
  fix v
  assume "v \<in> eqs_vars (eqs_subst \<theta> \<E>)"
  then obtain e where e: "e |\<in>| \<E>" and "v \<in> eq_vars (eq_subst \<theta> e)"
    by (auto simp: eqs_vars_def eqs_subst_def)
  then obtain w where "w \<in> eq_vars e" and "v \<in> ftv (vimg \<theta> w)"
    using eq_vars_eq_subst[of \<theta> e] by blast
  then show "v \<in> (\<Union>v \<in> eqs_vars \<E>. ftv (vimg \<theta> v))"
    using e by (blast intro: eqs_varsI)
qed

lemma valid_eq_subst: "valid_subst \<theta> \<Longrightarrow> valid_eq e \<Longrightarrow> valid_eq (eq_subst \<theta> e)"
  by (cases e) (simp add: valid_tsubst)

lemma valid_eqs_subst: "valid_subst \<theta> \<Longrightarrow> valid_eqs \<E> \<Longrightarrow> valid_eqs (eqs_subst \<theta> \<E>)"
  by (auto simp: valid_eqs_def fmember_eqs_subst valid_eq_subst)

lemma eq_subst_idle:
  assumes "sdom \<theta> \<inter> eq_vars e = {}"
  shows "eq_subst \<theta> e = e"
proof (cases e)
  case (Upair A B)
  then have "tsubst \<theta> A = A" and "tsubst \<theta> B = B"
    using assms by (auto intro: tsubst_idle)
  then show ?thesis
    using Upair by simp
qed

lemma eqs_subst_idle:
  assumes "sdom \<theta> \<inter> eqs_vars \<E> = {}"
  shows "eqs_subst \<theta> \<E> = \<E>"
proof -
  have "eq_subst \<theta> e = e" if "e |\<in>| \<E>" for e
    using assms that by (intro eq_subst_idle) (auto intro: eqs_varsI)
  then show ?thesis
    unfolding eqs_subst_def by (simp add: fimage_cong)
qed

lemma sdom_id_subst [simp]: "sdom id_subst = {}"
  by (simp add: sdom_def id_subst_def)

lemma eq_subst_id [simp]: "eq_subst id_subst e = e"
  by (cases e) simp

lemma eqs_subst_id [simp]: "eqs_subst id_subst \<E> = \<E>"
  by (rule fset_eqI) (auto simp: fmember_eqs_subst)

lemma ftv_env_fmempty [simp]: "ftv_env (Env fmempty \<rho>) = {Inr \<rho>}"
  by simp

lemma eqs_subst_scomp: "eqs_subst (\<theta> \<circ>\<^sub>s \<tau>) \<E> = eqs_subst \<tau> (eqs_subst \<theta> \<E>)"
proof -
  have *: "eq_subst (\<theta> \<circ>\<^sub>s \<tau>) e = eq_subst \<tau> (eq_subst \<theta> e)" for e
    by (cases e) (simp add: tsubst_scomp)
  show ?thesis
    unfolding eqs_subst_def fimage_fimage by (rule fimage_cong) (simp_all add: *)
qed

subsection \<open>Definition 5.7: generality of unifiers\<close>

text \<open>\<open>more_general \<theta> \<tau>\<close>: \<open>\<tau> = \<theta>\<tau>'\<close> for some substitution \<open>\<tau>'\<close>.  \<open>more_general_on \<theta> \<tau> V\<close>:
  \<open>\<tau>|\<^sub>V = (\<theta>\<tau>')|\<^sub>V\<close> for some \<open>\<tau>'\<close>.  \<open>mgu \<theta> \<E>\<close>: \<open>\<theta>\<close> is a most general unifier of \<open>\<E>\<close>.\<close>

definition more_general :: "subst \<Rightarrow> subst \<Rightarrow> bool" where
  "more_general \<theta> \<tau> \<longleftrightarrow> (\<exists>\<tau>'. valid_subst \<tau>' \<and> \<tau> = \<theta> \<circ>\<^sub>s \<tau>')"

definition more_general_on :: "subst \<Rightarrow> subst \<Rightarrow> (tvar + evar) set \<Rightarrow> bool" where
  "more_general_on \<theta> \<tau> V \<longleftrightarrow> (\<exists>\<tau>'. valid_subst \<tau>' \<and> srestrict \<tau> V = srestrict (\<theta> \<circ>\<^sub>s \<tau>') V)"

definition mgu :: "subst \<Rightarrow> teqs \<Rightarrow> bool" where
  "mgu \<theta> \<E> \<longleftrightarrow> unifier \<theta> \<E> \<and> (\<forall>\<tau>. unifier \<tau> \<E> \<longrightarrow> more_general \<theta> \<tau>)"

lemmas Definition_5_7 = more_general_def more_general_on_def mgu_def

lemma srestrict_eq_iff: "srestrict \<theta> V = srestrict \<tau> V \<longleftrightarrow> sagree \<theta> \<tau> V"
proof
  assume *: "srestrict \<theta> V = srestrict \<tau> V"
  show "sagree \<theta> \<tau> V"
    unfolding sagree_vimg
  proof
    fix v
    assume v: "v \<in> V"
    have "vimg (srestrict \<theta> V) v = vimg (srestrict \<tau> V) v"
      using * by simp
    then show "vimg \<theta> v = vimg \<tau> v"
      using v by (simp add: vimg_srestrict)
  qed
next
  assume "sagree \<theta> \<tau> V"
  then show "srestrict \<theta> V = srestrict \<tau> V"
    by (intro subst_eqI) (auto simp: sagree_vimg vimg_srestrict)
qed

lemma more_general_on_iff:
  "more_general_on \<theta> \<tau> V \<longleftrightarrow> (\<exists>\<tau>'. valid_subst \<tau>' \<and> (\<forall>v \<in> V. vimg \<tau> v = tsubst \<tau>' (vimg \<theta> v)))"
  by (simp add: more_general_on_def srestrict_eq_iff sagree_vimg)

subsection \<open>Definition 5.9: solved equations\<close>

text \<open>
  \<open>vsubst v T\<close> is \<open>[v \<mapsto> T]\<close> for a type variable or an environment type variable \<open>v\<close>.
  \<open>valid_vsubst v T\<close> says that it is a valid substitution mapping \<open>v\<close> to \<open>T\<close>; for an
  environment type variable, \<open>T\<close> is then an environment type.

  \<open>solved_in \<E> v T\<close>: the equation \<open>v \<overset>?= T\<close>, read in this orientation, is solved in \<open>\<E>\<close>.
  The variable \<open>v\<close> occurs nowhere else in \<open>\<E>\<close> (in particular not in \<open>T\<close>), and \<open>[v \<mapsto> T]\<close> is
  valid.  For a type variable, the validity says that \<open>T\<close> is a type, which holds for a set of
  type equations.  An equation is solved (\<open>eq_solved\<close>) if it is solved in one of its
  orientations, and its solved variables are the left-hand variables of such orientations.
  \<open>solved_vars \<E>\<close> is the set of solved variables of \<open>\<E>\<close> (note E4).

  \<open>represents \<sigma> \<E>\<close>: \<open>\<sigma>\<close> is a substitution represented by the solved set \<open>\<E>\<close>.  It is obtained
  by choosing a solved orientation \<open>ch e\<close> for each equation \<open>e\<close>, and it maps each chosen
  variable to the other side and every other variable to itself (note E4).
\<close>

definition vsubst :: "tvar + evar \<Rightarrow> ty \<Rightarrow> subst" where
  "vsubst v T = (case v of Inl \<alpha> \<Rightarrow> tsingle \<alpha> T
     | Inr \<rho> \<Rightarrow> (case T of TEnv E \<Rightarrow> esingle \<rho> E | _ \<Rightarrow> id_subst))"

definition valid_vsubst :: "tvar + evar \<Rightarrow> ty \<Rightarrow> bool" where
  "valid_vsubst v T \<longleftrightarrow> vimg (vsubst v T) v = T \<and> valid_subst (vsubst v T)"

lemma vsubst_Inl [simp]: "vsubst (Inl \<alpha>) T = tsingle \<alpha> T"
  by (simp add: vsubst_def)

lemma vsubst_Inr_TEnv [simp]: "vsubst (Inr \<rho>) (TEnv E) = esingle \<rho> E"
  by (simp add: vsubst_def)

lemma valid_vsubst_Inl [simp]: "valid_vsubst (Inl \<alpha>) T \<longleftrightarrow> valid_ty T"
  by (simp add: valid_vsubst_def valid_tsingle_iff)

lemma valid_vsubst_Inr: "valid_vsubst (Inr \<rho>) T \<longleftrightarrow> (\<exists>E. T = TEnv E \<and> valid_subst (esingle \<rho> E))"
proof
  assume *: "valid_vsubst (Inr \<rho>) T"
  show "\<exists>E. T = TEnv E \<and> valid_subst (esingle \<rho> E)"
  proof (cases T)
    case (TEnv E)
    then show ?thesis
      using * by (simp add: valid_vsubst_def)
  qed (use * in \<open>simp_all add: valid_vsubst_def vsubst_def\<close>)
next
  assume "\<exists>E. T = TEnv E \<and> valid_subst (esingle \<rho> E)"
  then show "valid_vsubst (Inr \<rho>) T"
    by (auto simp: valid_vsubst_def esingle_def)
qed

lemma valid_vsubst_TEnv [simp]: "valid_vsubst (Inr \<rho>) (TEnv E) \<longleftrightarrow> valid_subst (esingle \<rho> E)"
  by (simp add: valid_vsubst_Inr)

lemma valid_vsubstD:
  assumes "valid_vsubst v T"
  shows "vimg (vsubst v T) v = T" and "valid_subst (vsubst v T)" and "valid_ty T"
proof -
  show "vimg (vsubst v T) v = T" and v: "valid_subst (vsubst v T)"
    using assms by (simp_all add: valid_vsubst_def)
  show "valid_ty T"
  proof (cases v)
    case (Inl \<alpha>)
    then show ?thesis
      using assms by simp
  next
    case (Inr \<rho>)
    then obtain E where "T = TEnv E" and "valid_subst (esingle \<rho> E)"
      using assms by (auto simp: valid_vsubst_Inr)
    then show ?thesis
      by (simp add: valid_esingle_iff)
  qed
qed

lemma vimg_vsubst:
  assumes "valid_vsubst v T"
  shows "vimg (vsubst v T) w = (if w = v then T else var_ty w)"
proof (cases "w = v")
  case True
  then show ?thesis
    using assms by (simp add: valid_vsubst_def)
next
  case False
  show ?thesis
  proof (cases v)
    case (Inl \<alpha>)
    then show ?thesis
      using False by (cases w) (auto simp: tsingle_def)
  next
    case (Inr \<rho>)
    then obtain E where "T = TEnv E"
      using assms by (auto simp: valid_vsubst_Inr)
    then show ?thesis
      using False Inr by (cases w) (auto simp: esingle_def)
  qed
qed

lemma sdom_vsubst: "valid_vsubst v T \<Longrightarrow> sdom (vsubst v T) \<subseteq> {v}"
  by (auto simp: in_sdom_vimg vimg_vsubst split: if_splits)

lemma ftv_vimg_vsubst:
  "valid_vsubst v T \<Longrightarrow> ftv (vimg (vsubst v T) w) \<subseteq> (if w = v then ftv T else {w})"
  by (simp add: vimg_vsubst)

definition solved_in :: "teqs \<Rightarrow> tvar + evar \<Rightarrow> ty \<Rightarrow> bool" where
  "solved_in \<E> v T \<longleftrightarrow> Upair (var_ty v) T |\<in>| \<E> \<and> v \<notin> ftv T \<and>
     v \<notin> eqs_vars (\<E> |-| {|Upair (var_ty v) T|}) \<and> valid_vsubst v T"

definition eq_solved :: "teqs \<Rightarrow> teq \<Rightarrow> bool" where
  "eq_solved \<E> e \<longleftrightarrow> (\<exists>v T. e = Upair (var_ty v) T \<and> solved_in \<E> v T)"

definition solved_vars :: "teqs \<Rightarrow> (tvar + evar) set" where
  "solved_vars \<E> = {v. \<exists>T. solved_in \<E> v T}"

definition solved :: "teqs \<Rightarrow> bool" where
  "solved \<E> \<longleftrightarrow> (\<forall>e. e |\<in>| \<E> \<longrightarrow> eq_solved \<E> e)"

definition represents :: "subst \<Rightarrow> teqs \<Rightarrow> bool" where
  "represents \<sigma> \<E> \<longleftrightarrow> (\<exists>ch.
     (\<forall>e. e |\<in>| \<E> \<longrightarrow> e = Upair (var_ty (fst (ch e))) (snd (ch e)) \<and>
        solved_in \<E> (fst (ch e)) (snd (ch e)) \<and> vimg \<sigma> (fst (ch e)) = snd (ch e)) \<and>
     (\<forall>v. (\<forall>e. e |\<in>| \<E> \<longrightarrow> fst (ch e) \<noteq> v) \<longrightarrow> vimg \<sigma> v = var_ty v))"

lemmas Definition_5_9 = solved_in_def eq_solved_def solved_vars_def solved_def represents_def

lemma solved_inD:
  assumes "solved_in \<E> v T"
  shows "Upair (var_ty v) T |\<in>| \<E>" and "v \<notin> ftv T"
    and "v \<notin> eqs_vars (\<E> |-| {|Upair (var_ty v) T|})" and "valid_vsubst v T"
  using assms by (simp_all add: solved_in_def)

text \<open>A solved variable occurs only in its own equation.\<close>

lemma solved_in_occurs:
  assumes "solved_in \<E> v T" and "e |\<in>| \<E>" and "v \<in> eq_vars e"
  shows "e = Upair (var_ty v) T"
proof (rule ccontr)
  assume "e \<noteq> Upair (var_ty v) T"
  then have "e |\<in>| \<E> |-| {|Upair (var_ty v) T|}"
    using assms(2) by simp
  then show False
    using assms(1,3) by (auto simp: solved_in_def intro: eqs_varsI)
qed

lemma solved_in_unique:
  assumes "solved_in \<E> v T" and "solved_in \<E> v T'"
  shows "T = T'"
proof -
  have "Upair (var_ty v) T' = Upair (var_ty v) T"
    using assms solved_in_occurs[OF assms(1), of "Upair (var_ty v) T'"] by (auto simp: solved_in_def)
  then show ?thesis
    by auto
qed

lemma solved_in_var_neq: "solved_in \<E> v T \<Longrightarrow> T \<noteq> var_ty v"
  by (auto simp: solved_in_def)

subsection \<open>Definition 5.10: the unification transformation\<close>

text \<open>
  Notation 5.8 is not needed: environment types are finite maps (\<open>Env m \<rho>\<close> is
  \<open>{x\<^sub>1:A\<^sub>1}\<cdots>{x\<^sub>p:A\<^sub>p}\<rho>\<close> for the bindings \<open>x\<^sub>i:A\<^sub>i\<close> of \<open>m\<close>).

  For the rule Tr Etype Etype2 with the two sides \<open>Env m \<rho>\<close> and \<open>Env m' \<rho>'\<close>, the variables
  \<open>x\<^sub>1,\<dots>,x\<^sub>p\<close> are those bound on both sides.  By the remark after the rule, the PVar
  conditions allow no other split (\<open>etype2_split_forced\<close> below).  \<open>bdiff m m'\<close> is the part
  \<open>{y\<^sub>1:B\<^sub>1}\<cdots>{y\<^sub>q:B\<^sub>q}\<close> of \<open>m\<close> bound only on the left, and \<open>bdiff m' m\<close> the part
  \<open>{z\<^sub>1:C\<^sub>1}\<cdots>{z\<^sub>r:C\<^sub>r}\<close> of \<open>m'\<close> bound only on the right.  \<open>pair_eqs m m'\<close> is the set of
  equations \<open>A\<^sub>i \<overset>?= A'\<^sub>i\<close> between the types bound to the same \<open>x\<^sub>i\<close>.  \<open>etype2_cond\<close> is the
  conjunction of the PVar conditions and the three occurs conditions of the rule,
  \<open>etype2_subst\<close> is its substitution \<open>\<theta>\<close>, and \<open>etype2_eqs\<close> the new equations.
\<close>

definition bdiff :: "(var, ty) fmap \<Rightarrow> (var, ty) fmap \<Rightarrow> (var, ty) fmap" where
  "bdiff m m' = fmfilter (\<lambda>x. x |\<notin>| fmdom m') m"

definition pair_eqs :: "(var, ty) fmap \<Rightarrow> (var, ty) fmap \<Rightarrow> teqs" where
  "pair_eqs m m' = (\<lambda>x. Upair (the (fmlookup m x)) (the (fmlookup m' x))) |`| (fmdom m |\<inter>| fmdom m')"

definition etype2_cond :: "(var, ty) fmap \<Rightarrow> evar \<Rightarrow> (var, ty) fmap \<Rightarrow> evar \<Rightarrow> bool" where
  "etype2_cond m \<rho> m' \<rho>' \<longleftrightarrow>
    pvar \<rho> |\<inter>| fmdom (bdiff m' m) = {||} \<and> pvar \<rho>' |\<inter>| fmdom (bdiff m m') = {||} \<and>
    (\<forall>z C. fmlookup (bdiff m' m) z = Some C \<longrightarrow> Inr \<rho> \<notin> ftv C) \<and>
    (\<forall>y B. fmlookup (bdiff m m') y = Some B \<longrightarrow> Inr \<rho>' \<notin> ftv B) \<and>
    ((\<forall>y B. fmlookup (bdiff m m') y = Some B \<longrightarrow> Inr \<rho> \<notin> ftv B) \<or>
     (\<forall>z C. fmlookup (bdiff m' m) z = Some C \<longrightarrow> Inr \<rho>' \<notin> ftv C))"

definition etype2_subst :: "(var, ty) fmap \<Rightarrow> evar \<Rightarrow> (var, ty) fmap \<Rightarrow> evar \<Rightarrow> evar \<Rightarrow> subst" where
  "etype2_subst m \<rho> m' \<rho>' \<rho>'' =
    (TVar, (\<lambda>\<sigma>. Env fmempty \<sigma>)
      (\<rho> := Env (fmmap (tsubst (esingle \<rho>' (Env (bdiff m m') \<rho>''))) (bdiff m' m)) \<rho>'',
       \<rho>' := Env (fmmap (tsubst (esingle \<rho> (Env (bdiff m' m) \<rho>''))) (bdiff m m')) \<rho>''))"

definition etype2_eqs :: "(var, ty) fmap \<Rightarrow> evar \<Rightarrow> (var, ty) fmap \<Rightarrow> evar \<Rightarrow> evar \<Rightarrow> teqs" where
  "etype2_eqs m \<rho> m' \<rho>' \<rho>'' = eqs_subst (etype2_subst m \<rho> m' \<rho>' \<rho>'') (pair_eqs m m') |\<union>|
    {|Upair (TEnv (Env fmempty \<rho>))
        (TEnv (Env (fmmap (tsubst (etype2_subst m \<rho> m' \<rho>' \<rho>'')) (bdiff m' m)) \<rho>'')),
      Upair (TEnv (Env fmempty \<rho>'))
        (TEnv (Env (fmmap (tsubst (etype2_subst m \<rho> m' \<rho>' \<rho>'')) (bdiff m m')) \<rho>''))|}"

text \<open>
  The transformation \<open>(\<E>, V) \<Rrightarrow>\<^sub>u (\<E>', V')\<close> on pairs of a set of equations and a finite set of
  variables.  In each rule the displayed equation \<open>e\<close> is not in the rest \<open>\<E>\<close> (note E3), and
  "not solved" refers to the whole set \<open>finsert e \<E>\<close>.
\<close>

inductive utr :: "teqs \<times> (tvar + evar) fset \<Rightarrow> teqs \<times> (tvar + evar) fset \<Rightarrow> bool"
  (infix "\<Rrightarrow>\<^sub>u" 50) where
  TvarTvar: "e = Upair (TVar \<alpha>) (TVar \<alpha>) \<Longrightarrow> e |\<notin>| \<E> \<Longrightarrow> (finsert e \<E>, V) \<Rrightarrow>\<^sub>u (\<E>, V)"
| TvarType: "e = Upair (TVar \<alpha>) A \<Longrightarrow> e |\<notin>| \<E> \<Longrightarrow> \<not> eq_solved (finsert e \<E>) e \<Longrightarrow>
    Inl \<alpha> \<notin> ftv A \<Longrightarrow> (finsert e \<E>, V) \<Rrightarrow>\<^sub>u (finsert e (eqs_subst (tsingle \<alpha> A) \<E>), V)"
| FunFun: "e = Upair (A \<rightarrow> B) (C \<rightarrow> D) \<Longrightarrow> e |\<notin>| \<E> \<Longrightarrow>
    (finsert e \<E>, V) \<Rrightarrow>\<^sub>u (\<E> |\<union>| {|Upair A C, Upair B D|}, V)"
| EvarEvar: "e = Upair (TEnv (Env fmempty \<rho>)) (TEnv (Env fmempty \<rho>)) \<Longrightarrow> e |\<notin>| \<E> \<Longrightarrow>
    (finsert e \<E>, V) \<Rrightarrow>\<^sub>u (\<E>, V)"
| EvarEtype: "e = Upair (TEnv (Env fmempty \<rho>)) (TEnv E) \<Longrightarrow> e |\<notin>| \<E> \<Longrightarrow>
    \<not> eq_solved (finsert e \<E>) e \<Longrightarrow> valid_subst (esingle \<rho> E) \<Longrightarrow> Inr \<rho> \<notin> ftv_env E \<Longrightarrow>
    (finsert e \<E>, V) \<Rrightarrow>\<^sub>u (finsert e (eqs_subst (esingle \<rho> E) \<E>), V)"
| EtypeEtype1: "e = Upair (TEnv (Env m \<rho>)) (TEnv (Env m' \<rho>)) \<Longrightarrow> fmdom m = fmdom m' \<Longrightarrow>
    e |\<notin>| \<E> \<Longrightarrow> (finsert e \<E>, V) \<Rrightarrow>\<^sub>u (\<E> |\<union>| pair_eqs m m', V)"
| EtypeEtype2: "e = Upair (TEnv (Env m \<rho>)) (TEnv (Env m' \<rho>')) \<Longrightarrow> e |\<notin>| \<E> \<Longrightarrow>
    \<not> eq_solved (finsert e \<E>) e \<Longrightarrow> \<rho> \<noteq> \<rho>' \<Longrightarrow> Inr \<rho>'' |\<notin>| V \<Longrightarrow>
    pvar \<rho>'' = pvar \<rho> |\<union>| pvar \<rho>' \<Longrightarrow> etype2_cond m \<rho> m' \<rho>' \<Longrightarrow>
    (finsert e \<E>, V) \<Rrightarrow>\<^sub>u
      (eqs_subst (etype2_subst m \<rho> m' \<rho>' \<rho>'') \<E> |\<union>| etype2_eqs m \<rho> m' \<rho>' \<rho>'', finsert (Inr \<rho>'') V)"

abbreviation utr_steps :: "teqs \<times> (tvar + evar) fset \<Rightarrow> teqs \<times> (tvar + evar) fset \<Rightarrow> bool"
  (infix "\<Rrightarrow>\<^sub>u\<^sup>*" 50) where
  "S \<Rrightarrow>\<^sub>u\<^sup>* S' \<equiv> (\<Rrightarrow>\<^sub>u)\<^sup>*\<^sup>* S S'"

lemmas Definition_5_10 = utr.intros bdiff_def pair_eqs_def etype2_cond_def etype2_subst_def etype2_eqs_def

text \<open>The remarks after Tr Etype Etype2.  Both sides are valid, so the variables \<open>Z\<close> bound only
  on the right are prohibited variables of \<open>\<rho>'\<close>.  The PVar condition for the variables \<open>Y\<close>
  bound only on the left therefore forces the split: \<open>x\<^sub>1,\<dots>,x\<^sub>p\<close> are exactly the variables
  bound on both sides.  The condition "not solved" matters only when one side is a bare
  environment type variable.\<close>

lemma etype2_split_forced:
  assumes "fmdom m = X |\<union>| Y" and "fmdom m' = X |\<union>| Z" and "valid_env (Env m' \<rho>')"
    and "pvar \<rho>' |\<inter>| Y = {||}"
  shows "fmdom m |\<inter>| fmdom m' = X"
proof -
  have "Z |\<subseteq>| pvar \<rho>'"
    using assms(2,3) by auto
  then have "x |\<notin>| Z" if "x |\<in>| Y" for x
    using assms(4) that by auto
  then show ?thesis
    using assms(1,2) by (auto simp: fset_eq_iff)
qed

lemma eq_solved_etype_bare:
  assumes "eq_solved \<E> (Upair (TEnv (Env m \<rho>)) (TEnv (Env m' \<rho>')))"
  shows "m = fmempty \<or> m' = fmempty"
proof -
  obtain v T where "Upair (TEnv (Env m \<rho>)) (TEnv (Env m' \<rho>')) = Upair (var_ty v) T"
    using assms by (auto simp: eq_solved_def)
  then have "var_ty v = TEnv (Env m \<rho>) \<or> var_ty v = TEnv (Env m' \<rho>')"
    by auto
  then show ?thesis
    by (auto simp: var_ty_eq_TEnv)
qed

subsection \<open>Basic facts about the parts of environment types\<close>

lemma fmlookup_bdiff: "fmlookup (bdiff m m') x = (if x |\<in>| fmdom m' then None else fmlookup m x)"
  by (simp add: bdiff_def)

lemma fmdom_bdiff [simp]: "fmdom (bdiff m m') = fmdom m |-| fmdom m'"
  by (auto simp: bdiff_def)

lemma bdiff_SomeD: "fmlookup (bdiff m m') x = Some A \<Longrightarrow> fmlookup m x = Some A \<and> x |\<notin>| fmdom m'"
  by (simp add: fmlookup_bdiff split: if_splits)

lemma fmember_pair_eqs:
  "e |\<in>| pair_eqs m m' \<longleftrightarrow>
    (\<exists>x A A'. fmlookup m x = Some A \<and> fmlookup m' x = Some A' \<and> e = Upair A A')"
proof
  assume "e |\<in>| pair_eqs m m'"
  then obtain x where x: "x |\<in>| fmdom m" "x |\<in>| fmdom m'"
    and e: "e = Upair (the (fmlookup m x)) (the (fmlookup m' x))"
    by (auto simp: pair_eqs_def)
  then obtain A A' where "fmlookup m x = Some A" and "fmlookup m' x = Some A'"
    by (auto simp: fmlookup_dom_iff)
  then show "\<exists>x A A'. fmlookup m x = Some A \<and> fmlookup m' x = Some A' \<and> e = Upair A A'"
    using e by (intro exI[of _ x] exI[of _ A] exI[of _ A']) simp
next
  assume "\<exists>x A A'. fmlookup m x = Some A \<and> fmlookup m' x = Some A' \<and> e = Upair A A'"
  then obtain x A A' where "fmlookup m x = Some A" and "fmlookup m' x = Some A'" and "e = Upair A A'"
    by blast
  then show "e |\<in>| pair_eqs m m'"
    unfolding pair_eqs_def by (intro fimage_eqI[where x = x]) (auto intro: fmdomI)
qed

lemma Upair_commute: "Upair a b = Upair b a"
  by auto

lemma pair_eqs_sym: "pair_eqs m' m = pair_eqs m m'"
proof (rule fset_eqI)
  have *: "e |\<in>| pair_eqs n n'" if h: "e |\<in>| pair_eqs n' n" for e n n'
  proof -
    obtain x A A' where "fmlookup n' x = Some A" and "fmlookup n x = Some A'" and "e = Upair A A'"
      using h unfolding fmember_pair_eqs by blast
    then show ?thesis
      unfolding fmember_pair_eqs by (intro exI[of _ x] exI[of _ A'] exI[of _ A]) simp
  qed
  fix e
  show "e |\<in>| pair_eqs m' m \<longleftrightarrow> e |\<in>| pair_eqs m m'"
    using *[of e m m'] *[of e m' m] by blast
qed

lemma valid_eqs_pair_eqs:
  assumes "valid_env (Env m \<rho>)" and "valid_env (Env m' \<rho>')"
  shows "valid_eqs (pair_eqs m m')"
  using assms by (auto simp: valid_eqs_def fmember_pair_eqs)

lemma eqs_vars_pair_eqs: "eqs_vars (pair_eqs m m') \<subseteq> ftv_env (Env m \<rho>) \<union> ftv_env (Env m' \<rho>')"
proof
  fix v
  assume "v \<in> eqs_vars (pair_eqs m m')"
  then obtain x A A' where "fmlookup m x = Some A" "fmlookup m' x = Some A'" "v \<in> ftv A \<union> ftv A'"
    by (auto simp: fmember_pair_eqs elim!: eqs_varsE)
  then show "v \<in> ftv_env (Env m \<rho>) \<union> ftv_env (Env m' \<rho>')"
    using ftv_sub_ftv_env[OF fmran'I] by blast
qed

lemma ftv_env_subset:
  assumes "\<And>x A. fmlookup m x = Some A \<Longrightarrow> ftv A \<subseteq> X"
  shows "ftv_env (Env m \<rho>) \<subseteq> insert (Inr \<rho>) X"
  unfolding subset_iff ftv_env_iff using assms by blast

lemma ftv_sub_ftv_env_lookup: "fmlookup m x = Some A \<Longrightarrow> ftv A \<subseteq> ftv_env (Env m \<rho>)"
  by (rule ftv_sub_ftv_env[OF fmran'I])

lemma valid_env_bdiff: "valid_env (Env m \<rho>) \<Longrightarrow> pvar \<rho> |\<subseteq>| pvar \<rho>'' \<Longrightarrow> valid_env (Env (bdiff m m') \<rho>'')"
  by (auto simp: fmlookup_bdiff split: if_splits)

subsection \<open>The substitution of Tr Etype Etype2 (note E6)\<close>

lemma etype2_subst_sym: "\<rho> \<noteq> \<rho>' \<Longrightarrow> etype2_subst m' \<rho>' m \<rho> \<rho>'' = etype2_subst m \<rho> m' \<rho>' \<rho>''"
  by (simp add: etype2_subst_def fun_upd_twist)

lemma etype2_cond_sym: "etype2_cond m' \<rho>' m \<rho> \<longleftrightarrow> etype2_cond m \<rho> m' \<rho>'"
  by (auto simp: etype2_cond_def)

lemma etype2_eqs_sym: "\<rho> \<noteq> \<rho>' \<Longrightarrow> etype2_eqs m' \<rho>' m \<rho> \<rho>'' = etype2_eqs m \<rho> m' \<rho>' \<rho>''"
  by (auto simp: etype2_eqs_def etype2_subst_sym pair_eqs_sym)

lemma etype2_subst_apply:
  "fst (etype2_subst m \<rho> m' \<rho>' \<rho>'') = TVar"
  "\<rho> \<noteq> \<rho>' \<Longrightarrow> snd (etype2_subst m \<rho> m' \<rho>' \<rho>'') \<rho> =
     Env (fmmap (tsubst (esingle \<rho>' (Env (bdiff m m') \<rho>''))) (bdiff m' m)) \<rho>''"
  "snd (etype2_subst m \<rho> m' \<rho>' \<rho>'') \<rho>' =
     Env (fmmap (tsubst (esingle \<rho> (Env (bdiff m' m) \<rho>''))) (bdiff m m')) \<rho>''"
  "\<sigma> \<noteq> \<rho> \<Longrightarrow> \<sigma> \<noteq> \<rho>' \<Longrightarrow> snd (etype2_subst m \<rho> m' \<rho>' \<rho>'') \<sigma> = Env fmempty \<sigma>"
  by (simp_all add: etype2_subst_def)

lemma vimg_etype2_subst:
  assumes "\<rho> \<noteq> \<rho>'"
  shows "vimg (etype2_subst m \<rho> m' \<rho>' \<rho>'') v =
    (if v = Inr \<rho> then TEnv (Env (fmmap (tsubst (esingle \<rho>' (Env (bdiff m m') \<rho>''))) (bdiff m' m)) \<rho>'')
     else if v = Inr \<rho>' then TEnv (Env (fmmap (tsubst (esingle \<rho> (Env (bdiff m' m) \<rho>''))) (bdiff m m')) \<rho>'')
     else var_ty v)"
  using assms by (cases v) (auto simp: etype2_subst_def)

lemma sdom_etype2_subst: "sdom (etype2_subst m \<rho> m' \<rho>' \<rho>'') \<subseteq> {Inr \<rho>, Inr \<rho>'}"
  by (auto simp: sdom_def etype2_subst_def split: if_splits)

text \<open>Note E6: \<open>C\<^sub>k\<^sup>\<theta> = C\<^sub>k\<^sup>[\<^sup>\<rho>\<^sup>' \<^sup>\<mapsto> \<^sup>{\<^sup>y\<^sup>:\<^sup>B\<^sup>}\<^sup>\<rho>\<^sup>'\<^sup>'\<^sup>]\<close> and \<open>B\<^sub>j\<^sup>\<theta> = B\<^sub>j\<^sup>[\<^sup>\<rho> \<^sup>\<mapsto> \<^sup>{\<^sup>z\<^sup>:\<^sup>C\<^sup>}\<^sup>\<rho>\<^sup>'\<^sup>'\<^sup>]\<close>, so
  that \<open>\<rho>\<^sup>\<theta> = {z\<^sub>1:C\<^sub>1\<^sup>\<theta>}\<cdots>{z\<^sub>r:C\<^sub>r\<^sup>\<theta>}\<rho>''\<close> and \<open>\<rho>'\<^sup>\<theta> = {y\<^sub>1:B\<^sub>1\<^sup>\<theta>}\<cdots>{y\<^sub>q:B\<^sub>q\<^sup>\<theta>}\<rho>''\<close>.\<close>

lemma etype2_subst_right:
  assumes "etype2_cond m \<rho> m' \<rho>'" and "\<rho> \<noteq> \<rho>'" and "fmlookup (bdiff m' m) z = Some C"
  shows "tsubst (etype2_subst m \<rho> m' \<rho>' \<rho>'') C = tsubst (esingle \<rho>' (Env (bdiff m m') \<rho>'')) C"
proof (rule tsubst_cong)
  have \<rho>C: "Inr \<rho> \<notin> ftv C"
    using assms(1,3) by (auto simp: etype2_cond_def)
  show "sagree (etype2_subst m \<rho> m' \<rho>' \<rho>'') (esingle \<rho>' (Env (bdiff m m') \<rho>'')) (ftv C)"
    unfolding sagree_vimg
  proof
    fix v
    assume v: "v \<in> ftv C"
    show "vimg (etype2_subst m \<rho> m' \<rho>' \<rho>'') v = vimg (esingle \<rho>' (Env (bdiff m m') \<rho>'')) v"
    proof (cases "v = Inr \<rho>'")
      case True
      then have "\<forall>y B. fmlookup (bdiff m m') y = Some B \<longrightarrow> Inr \<rho> \<notin> ftv B"
        using assms(1,3) v by (auto simp: etype2_cond_def)
      then have "fmmap (tsubst (esingle \<rho> (Env (bdiff m' m) \<rho>''))) (bdiff m m') = bdiff m m'"
        by (intro fmap.map_ident_strong) (auto simp: tsubst_esingle_idle fmlookup_ran'_iff)
      then show ?thesis
        using True by (simp add: etype2_subst_apply)
    next
      case False
      moreover have "v \<noteq> Inr \<rho>"
        using v \<rho>C by auto
      ultimately show ?thesis
        by (cases v) (auto simp: etype2_subst_apply)
    qed
  qed
qed

lemma etype2_subst_left:
  assumes "etype2_cond m \<rho> m' \<rho>'" and "\<rho> \<noteq> \<rho>'" and "fmlookup (bdiff m m') y = Some B"
  shows "tsubst (etype2_subst m \<rho> m' \<rho>' \<rho>'') B = tsubst (esingle \<rho> (Env (bdiff m' m) \<rho>'')) B"
  using etype2_subst_right[of m' \<rho>' m \<rho> y B \<rho>''] assms
  by (simp add: etype2_cond_sym etype2_subst_sym)

lemma snd_etype2_subst:
  assumes "etype2_cond m \<rho> m' \<rho>'" and "\<rho> \<noteq> \<rho>'"
  shows "snd (etype2_subst m \<rho> m' \<rho>' \<rho>'') \<rho> =
      Env (fmmap (tsubst (etype2_subst m \<rho> m' \<rho>' \<rho>'')) (bdiff m' m)) \<rho>''"
    and "snd (etype2_subst m \<rho> m' \<rho>' \<rho>'') \<rho>' =
      Env (fmmap (tsubst (etype2_subst m \<rho> m' \<rho>' \<rho>'')) (bdiff m m')) \<rho>''"
proof -
  have "fmmap (tsubst (esingle \<rho>' (Env (bdiff m m') \<rho>''))) (bdiff m' m) =
      fmmap (tsubst (etype2_subst m \<rho> m' \<rho>' \<rho>'')) (bdiff m' m)"
    by (rule fmap.map_cong0) (auto simp: fmlookup_ran'_iff etype2_subst_right[OF assms])
  then show "snd (etype2_subst m \<rho> m' \<rho>' \<rho>'') \<rho> =
      Env (fmmap (tsubst (etype2_subst m \<rho> m' \<rho>' \<rho>'')) (bdiff m' m)) \<rho>''"
    using assms(2) by (simp add: etype2_subst_def)
  have "fmmap (tsubst (esingle \<rho> (Env (bdiff m' m) \<rho>''))) (bdiff m m') =
      fmmap (tsubst (etype2_subst m \<rho> m' \<rho>' \<rho>'')) (bdiff m m')"
    by (rule fmap.map_cong0) (auto simp: fmlookup_ran'_iff etype2_subst_left[OF assms])
  then show "snd (etype2_subst m \<rho> m' \<rho>' \<rho>'') \<rho>' =
      Env (fmmap (tsubst (etype2_subst m \<rho> m' \<rho>' \<rho>'')) (bdiff m m')) \<rho>''"
    using assms(2) by (simp add: etype2_subst_def)
qed

text \<open>So the two new environment equations of Tr Etype Etype2 are \<open>\<rho> \<overset>?= \<rho>\<^sup>\<theta>\<close> and
  \<open>\<rho>' \<overset>?= \<rho>'\<^sup>\<theta>\<close> (note E6).\<close>

lemma etype2_eqs_vimg:
  assumes "etype2_cond m \<rho> m' \<rho>'" and "\<rho> \<noteq> \<rho>'"
  shows "etype2_eqs m \<rho> m' \<rho>' \<rho>'' =
    eqs_subst (etype2_subst m \<rho> m' \<rho>' \<rho>'') (pair_eqs m m') |\<union>|
    {|Upair (var_ty (Inr \<rho>)) (vimg (etype2_subst m \<rho> m' \<rho>' \<rho>'') (Inr \<rho>)),
      Upair (var_ty (Inr \<rho>')) (vimg (etype2_subst m \<rho> m' \<rho>' \<rho>'') (Inr \<rho>'))|}"
  using snd_etype2_subst[OF assms] by (simp add: etype2_eqs_def)

lemma valid_esingle_two:
  assumes "\<rho> \<noteq> \<rho>'" and "valid_subst (esingle \<rho> E)" and "valid_subst (esingle \<rho>' E')"
  shows "valid_subst (TVar, (\<lambda>\<sigma>. Env fmempty \<sigma>)(\<rho> := E, \<rho>' := E'))"
proof -
  have e: "valid_env E" "edom E |\<inter>| pvar \<rho> = {||}" "pvar \<rho> |\<subseteq>| pvar (erow E)"
    using assms(2) by (simp_all add: valid_esingle_iff)
  have e': "valid_env E'" "edom E' |\<inter>| pvar \<rho>' = {||}" "pvar \<rho>' |\<subseteq>| pvar (erow E')"
    using assms(3) by (simp_all add: valid_esingle_iff)
  have "sdom (TVar, (\<lambda>\<sigma>. Env fmempty \<sigma>)(\<rho> := E, \<rho>' := E')) \<subseteq> {Inr \<rho>, Inr \<rho>'}"
    by (auto simp: sdom_def split: if_splits)
  then have "finite (sdom (TVar, (\<lambda>\<sigma>. Env fmempty \<sigma>)(\<rho> := E, \<rho>' := E')))"
    by (rule finite_subset) simp
  then show ?thesis
    using e e' assms(1) unfolding valid_subst_def by (auto simp del: valid_env_iff)
qed

lemma valid_etype2_subst:
  assumes "valid_env (Env m \<rho>)" and "valid_env (Env m' \<rho>')" and "etype2_cond m \<rho> m' \<rho>'"
    and "\<rho> \<noteq> \<rho>'" and "pvar \<rho>'' = pvar \<rho> |\<union>| pvar \<rho>'"
  shows "valid_subst (etype2_subst m \<rho> m' \<rho>' \<rho>'')"
proof -
  have c1: "pvar \<rho> |\<inter>| fmdom (bdiff m' m) = {||}" and c2: "pvar \<rho>' |\<inter>| fmdom (bdiff m m') = {||}"
    using assms(3) by (simp_all add: etype2_cond_def)
  have vB: "valid_env (Env (bdiff m m') \<rho>'')"
    using assms(5) by (intro valid_env_bdiff[OF assms(1)]) auto
  have vC: "valid_env (Env (bdiff m' m) \<rho>'')"
    using assms(5) by (intro valid_env_bdiff[OF assms(2)]) auto
  have \<sigma>1: "valid_subst (esingle \<rho>' (Env (bdiff m m') \<rho>''))"
    using vB c2 assms(5) by (auto simp: valid_esingle_iff)
  have \<sigma>2: "valid_subst (esingle \<rho> (Env (bdiff m' m) \<rho>''))"
    using vC c1 assms(5) by (auto simp: valid_esingle_iff)
  have "valid_env (Env (fmmap (tsubst (esingle \<rho>' (Env (bdiff m m') \<rho>''))) (bdiff m' m)) \<rho>'')"
    using vC \<sigma>1 by (auto intro: valid_tsubst)
  then have e1: "valid_subst (esingle \<rho> (Env (fmmap (tsubst (esingle \<rho>' (Env (bdiff m m') \<rho>''))) (bdiff m' m)) \<rho>''))"
    using c1 assms(5) by (auto simp: valid_esingle_iff)
  have "valid_env (Env (fmmap (tsubst (esingle \<rho> (Env (bdiff m' m) \<rho>''))) (bdiff m m')) \<rho>'')"
    using vB \<sigma>2 by (auto intro: valid_tsubst)
  then have e2: "valid_subst (esingle \<rho>' (Env (fmmap (tsubst (esingle \<rho> (Env (bdiff m' m) \<rho>''))) (bdiff m m')) \<rho>''))"
    using c2 assms(5) by (auto simp: valid_esingle_iff)
  show ?thesis
    unfolding etype2_subst_def using valid_esingle_two[OF assms(4) e1 e2] .
qed

lemma ftv_vimg_etype2_subst:
  assumes "\<rho> \<noteq> \<rho>'"
  shows "ftv (vimg (etype2_subst m \<rho> m' \<rho>' \<rho>'') v) \<subseteq>
    insert v (insert (Inr \<rho>'') (ftv_env (Env m \<rho>) \<union> ftv_env (Env m' \<rho>')))"
proof -
  let ?X = "insert (Inr \<rho>'') (ftv_env (Env m \<rho>) \<union> ftv_env (Env m' \<rho>'))"
  have B: "ftv B \<subseteq> ?X" if "fmlookup (bdiff m m') y = Some B" for y B
    using ftv_sub_ftv_env_lookup[of m y B \<rho>] bdiff_SomeD[OF that] by blast
  have C: "ftv C \<subseteq> ?X" if "fmlookup (bdiff m' m) z = Some C" for z C
    using ftv_sub_ftv_env_lookup[of m' z C \<rho>'] bdiff_SomeD[OF that] by blast
  have eB: "ftv_env (Env (bdiff m m') \<rho>'') \<subseteq> ?X"
  proof -
    have "ftv_env (Env (bdiff m m') \<rho>'') \<subseteq> insert (Inr \<rho>'') ?X"
      by (rule ftv_env_subset) (rule B)
    then show ?thesis
      by blast
  qed
  have eC: "ftv_env (Env (bdiff m' m) \<rho>'') \<subseteq> ?X"
  proof -
    have "ftv_env (Env (bdiff m' m) \<rho>'') \<subseteq> insert (Inr \<rho>'') ?X"
      by (rule ftv_env_subset) (rule C)
    then show ?thesis
      by blast
  qed
  have single: "ftv (tsubst (esingle \<sigma> F) A) \<subseteq> ?X"
    if "ftv A \<subseteq> ?X" and "ftv_env F \<subseteq> ?X" for \<sigma> F A
  proof -
    have "ftv (tsubst (esingle \<sigma> F) A) \<subseteq> (\<Union>w \<in> ftv A. ftv (vimg (esingle \<sigma> F) w))"
      by (rule ftv_tsubst)
    also have "\<dots> \<subseteq> ?X"
    proof
      fix u
      assume "u \<in> (\<Union>w \<in> ftv A. ftv (vimg (esingle \<sigma> F) w))"
      then obtain w where w: "w \<in> ftv A" "u \<in> ftv (vimg (esingle \<sigma> F) w)"
        by blast
      show "u \<in> ?X"
      proof (cases "w = Inr \<sigma>")
        case True
        then have "u \<in> ftv_env F"
          using w(2) by (simp add: vimg_esingle del: ftv_env.simps)
        then show ?thesis
          using that(2) by blast
      next
        case False
        then have "u = w"
          using w(2) by (simp add: vimg_esingle)
        then show ?thesis
          using w(1) that(1) by blast
      qed
    qed
    finally show ?thesis .
  qed
  have rho: "ftv_env (Env (fmmap (tsubst (esingle \<rho>' (Env (bdiff m m') \<rho>''))) (bdiff m' m)) \<rho>'') \<subseteq> ?X"
  proof -
    have "ftv_env (Env (fmmap (tsubst (esingle \<rho>' (Env (bdiff m m') \<rho>''))) (bdiff m' m)) \<rho>'') \<subseteq>
        insert (Inr \<rho>'') ?X"
    proof (rule ftv_env_subset)
      fix x A
      assume "fmlookup (fmmap (tsubst (esingle \<rho>' (Env (bdiff m m') \<rho>''))) (bdiff m' m)) x = Some A"
      then obtain C where "fmlookup (bdiff m' m) x = Some C"
        and "A = tsubst (esingle \<rho>' (Env (bdiff m m') \<rho>'')) C"
        by auto
      then show "ftv A \<subseteq> ?X"
        using single C eB by blast
    qed
    then show ?thesis
      by blast
  qed
  have rho': "ftv_env (Env (fmmap (tsubst (esingle \<rho> (Env (bdiff m' m) \<rho>''))) (bdiff m m')) \<rho>'') \<subseteq> ?X"
  proof -
    have "ftv_env (Env (fmmap (tsubst (esingle \<rho> (Env (bdiff m' m) \<rho>''))) (bdiff m m')) \<rho>'') \<subseteq>
        insert (Inr \<rho>'') ?X"
    proof (rule ftv_env_subset)
      fix x A
      assume "fmlookup (fmmap (tsubst (esingle \<rho> (Env (bdiff m' m) \<rho>''))) (bdiff m m')) x = Some A"
      then obtain B where "fmlookup (bdiff m m') x = Some B"
        and "A = tsubst (esingle \<rho> (Env (bdiff m' m) \<rho>'')) B"
        by auto
      then show "ftv A \<subseteq> ?X"
        using single B eC by blast
    qed
    then show ?thesis
      by blast
  qed
  show ?thesis
  proof (cases "v = Inr \<rho>")
    case True
    then show ?thesis
      using rho assms by (auto simp: vimg_etype2_subst etype2_subst_apply simp del: ftv_env.simps)
  next
    case False
    show ?thesis
    proof (cases "v = Inr \<rho>'")
      case True
      then show ?thesis
        using rho' by (auto simp: vimg_etype2_subst etype2_subst_apply simp del: ftv_env.simps)
    next
      case False
      then show ?thesis
        using \<open>v \<noteq> Inr \<rho>\<close> assms by (simp add: vimg_etype2_subst)
    qed
  qed
qed

subsection \<open>Lemma 5.10.1: invariants of the transformation\<close>

text \<open>\<open>uinv (\<E>, V)\<close>: \<open>\<E>\<close> is a set of type equations and \<open>V\<close> contains its variables.  \<open>V\<close> is
  finite since it is an \<open>fset\<close> (note E3).\<close>

definition uinv :: "teqs \<times> (tvar + evar) fset \<Rightarrow> bool" where
  "uinv S \<longleftrightarrow> valid_eqs (fst S) \<and> eqs_vars (fst S) \<subseteq> fset (snd S)"

lemma uinv_iff [simp]: "uinv (\<E>, V) \<longleftrightarrow> valid_eqs \<E> \<and> eqs_vars \<E> \<subseteq> fset V"
  by (simp add: uinv_def)

text \<open>Part 1: the fresh \<open>\<rho>''\<close> of Tr Etype Etype2 exists, for any set of prohibited variables.\<close>

lemma fresh_evar: "\<exists>\<rho>''. Inr \<rho>'' |\<notin>| V \<and> pvar \<rho>'' = X"
proof -
  have "finite (Inr -` fset V :: evar set)"
    by (rule finite_vimageI) simp_all
  then have "infinite ({\<rho>. pvar \<rho> = X} - Inr -` fset V)"
    using pvar_inverse_infinite by (rule Diff_infinite_finite)
  then obtain \<rho>'' where "\<rho>'' \<in> {\<rho>. pvar \<rho> = X} - Inr -` fset V"
    using infinite_imp_nonempty by blast
  then show ?thesis
    by auto
qed

lemma eqs_vars_eqs_subst_subset:
  assumes "\<And>w. w \<in> eqs_vars \<E> \<Longrightarrow> ftv (vimg \<theta> w) \<subseteq> X"
  shows "eqs_vars (eqs_subst \<theta> \<E>) \<subseteq> X"
  using eqs_vars_eqs_subst[of \<theta> \<E>] assms by blast

text \<open>Part 2: the transformation preserves the invariant, and the set of variables grows.\<close>

lemma utr_uinv:
  assumes "S \<Rrightarrow>\<^sub>u S'" and "uinv S"
  shows "uinv S' \<and> fset (snd S) \<subseteq> fset (snd S')"
  using assms(1)
proof cases
  case (TvarTvar e \<alpha> \<E> V)
  then show ?thesis
    using assms(2) by auto
next
  case (TvarType e \<alpha> A \<E> V)
  have vA: "valid_ty A" and AV: "ftv A \<subseteq> fset V" and v\<E>: "valid_eqs \<E>" and \<E>V: "eqs_vars \<E> \<subseteq> fset V"
    and \<alpha>V: "Inl \<alpha> \<in> fset V"
    using assms(2) TvarType by auto
  have "valid_subst (tsingle \<alpha> A)"
    using vA by (simp add: valid_tsingle_iff)
  then have "valid_eqs (eqs_subst (tsingle \<alpha> A) \<E>)"
    using v\<E> by (rule valid_eqs_subst)
  moreover have "eqs_vars (eqs_subst (tsingle \<alpha> A) \<E>) \<subseteq> fset V"
    using \<E>V AV by (intro eqs_vars_eqs_subst_subset) (auto simp: vimg_tsingle)
  ultimately show ?thesis
    using assms(2) TvarType by auto
next
  case (FunFun e A B C D \<E> V)
  then show ?thesis
    using assms(2) by auto
next
  case (EvarEvar e \<rho> \<E> V)
  then show ?thesis
    using assms(2) by auto
next
  case (EvarEtype e \<rho> E \<E> V)
  have EV: "ftv_env E \<subseteq> fset V" and v\<E>: "valid_eqs \<E>" and \<E>V: "eqs_vars \<E> \<subseteq> fset V"
    using assms(2) EvarEtype by auto
  have "valid_eqs (eqs_subst (esingle \<rho> E) \<E>)"
    using \<open>valid_subst (esingle \<rho> E)\<close> v\<E> by (rule valid_eqs_subst)
  moreover have "eqs_vars (eqs_subst (esingle \<rho> E) \<E>) \<subseteq> fset V"
    using \<E>V EV by (intro eqs_vars_eqs_subst_subset) (auto simp: vimg_esingle)
  ultimately show ?thesis
    using assms(2) EvarEtype by auto
next
  case (EtypeEtype1 e m \<rho> m' \<E> V)
  have "valid_env (Env m \<rho>)" and "valid_env (Env m' \<rho>)"
    using assms(2) EtypeEtype1 by auto
  then have "valid_eqs (pair_eqs m m')"
    by (rule valid_eqs_pair_eqs)
  moreover have "eqs_vars (pair_eqs m m') \<subseteq> fset V"
  proof -
    have "ftv_env (Env m \<rho>) \<union> ftv_env (Env m' \<rho>) \<subseteq> fset V"
      using assms(2) EtypeEtype1 by (auto simp del: ftv_env.simps)
    then show ?thesis
      using eqs_vars_pair_eqs[of m m' \<rho> \<rho>] by blast
  qed
  ultimately show ?thesis
    using assms(2) EtypeEtype1 by auto
next
  case (EtypeEtype2 e m \<rho> m' \<rho>' \<E> \<rho>'' V)
  let ?\<theta> = "etype2_subst m \<rho> m' \<rho>' \<rho>''"
  have vL: "valid_env (Env m \<rho>)" and vR: "valid_env (Env m' \<rho>')" and v\<E>: "valid_eqs \<E>"
    using assms(2) EtypeEtype2 by auto
  have LV: "ftv_env (Env m \<rho>) \<subseteq> fset V" and RV: "ftv_env (Env m' \<rho>') \<subseteq> fset V"
    and \<E>V: "eqs_vars \<E> \<subseteq> fset V"
    using assms(2) EtypeEtype2 by (auto simp del: ftv_env.simps)
  have v\<theta>: "valid_subst ?\<theta>"
    using vL vR EtypeEtype2 by (intro valid_etype2_subst) simp_all
  have img: "ftv (vimg ?\<theta> w) \<subseteq> insert w (fset (finsert (Inr \<rho>'') V))" for w
  proof -
    have "ftv (vimg ?\<theta> w) \<subseteq> insert w (insert (Inr \<rho>'') (fset V))"
      using ftv_vimg_etype2_subst[OF \<open>\<rho> \<noteq> \<rho>'\<close>, of m m' \<rho>'' w] LV RV by blast
    then show ?thesis
      by simp
  qed
  have \<rho>\<rho>': "Inr \<rho> \<in> fset V" "Inr \<rho>' \<in> fset V"
    using LV RV ftv_env_iff[of "Inr \<rho>" m \<rho>] ftv_env_iff[of "Inr \<rho>'" m' \<rho>'] by blast+
  have "valid_eqs (eqs_subst ?\<theta> \<E>)"
    using v\<theta> v\<E> by (rule valid_eqs_subst)
  moreover have "eqs_vars (eqs_subst ?\<theta> \<E>) \<subseteq> fset (finsert (Inr \<rho>'') V)"
    using \<E>V img by (intro eqs_vars_eqs_subst_subset) blast
  moreover have "valid_eqs (eqs_subst ?\<theta> (pair_eqs m m'))"
    using v\<theta> valid_eqs_pair_eqs[OF vL vR] by (rule valid_eqs_subst)
  moreover have "eqs_vars (eqs_subst ?\<theta> (pair_eqs m m')) \<subseteq> fset (finsert (Inr \<rho>'') V)"
    using eqs_vars_pair_eqs[of m m' \<rho> \<rho>'] LV RV img
    by (intro eqs_vars_eqs_subst_subset) blast
  moreover have "valid_ty (vimg ?\<theta> (Inr \<rho>))" and "valid_ty (vimg ?\<theta> (Inr \<rho>'))"
    using v\<theta> by (simp_all add: valid_substD)
  moreover have "ftv (vimg ?\<theta> (Inr \<rho>)) \<subseteq> fset (finsert (Inr \<rho>'') V)"
    and "ftv (vimg ?\<theta> (Inr \<rho>')) \<subseteq> fset (finsert (Inr \<rho>'') V)"
    using img[of "Inr \<rho>"] img[of "Inr \<rho>'"] \<rho>\<rho>' by auto
  ultimately show ?thesis
    using EtypeEtype2 \<rho>\<rho>' by (auto simp: etype2_eqs_vimg)
qed

lemmas Lemma_5_10_1 = fresh_evar utr_uinv

lemma utr_steps_uinv:
  assumes "S \<Rrightarrow>\<^sub>u\<^sup>* S'" and "uinv S"
  shows "uinv S' \<and> fset (snd S) \<subseteq> fset (snd S')"
  using assms by (induction rule: rtranclp_induct) (auto dest: utr_uinv)

subsection \<open>Lemma 5.12\<close>

text \<open>A substitution that agrees with \<open>\<tau>\<close> after \<open>\<tau>\<close> is applied to it, on its domain, is
  absorbed by \<open>\<tau>\<close>.\<close>

lemma scomp_absorb:
  assumes "\<And>v. v \<in> sdom \<theta> \<Longrightarrow> tsubst \<tau> (vimg \<theta> v) = vimg \<tau> v"
  shows "\<theta> \<circ>\<^sub>s \<tau> = \<tau>"
proof (rule subst_eqI)
  fix v
  show "vimg (\<theta> \<circ>\<^sub>s \<tau>) v = vimg \<tau> v"
  proof (cases "v \<in> sdom \<theta>")
    case True
    then show ?thesis
      using assms by simp
  next
    case False
    then show ?thesis
      by (simp add: in_sdom_vimg)
  qed
qed

lemma scomp_tsingle_absorb: "tsubst \<tau> A = fst \<tau> \<alpha> \<Longrightarrow> tsingle \<alpha> A \<circ>\<^sub>s \<tau> = \<tau>"
  using sdom_tsingle[of \<alpha> A] by (intro scomp_absorb) (auto simp: vimg_tsingle)

lemma scomp_esingle_absorb: "esubst \<tau> E = snd \<tau> \<rho> \<Longrightarrow> esingle \<rho> E \<circ>\<^sub>s \<tau> = \<tau>"
  using sdom_esingle[of \<rho> E] by (intro scomp_absorb) (auto simp: vimg_esingle)

lemma unifier_eqs_subst_absorb:
  "\<theta> \<circ>\<^sub>s \<tau> = \<tau> \<Longrightarrow> unifier \<tau> (eqs_subst \<theta> \<E>) \<longleftrightarrow> unifier \<tau> \<E>"
  by (auto simp: unifier_def fmember_eqs_subst unifies_eq_subst)

text \<open>The displayed equation of Tr Etype Etype2 is unified by every unifier of the result.\<close>

lemma etype2_displayed:
  assumes "etype2_cond m \<rho> m' \<rho>'" and "\<rho> \<noteq> \<rho>'"
    and "etype2_subst m \<rho> m' \<rho>' \<rho>'' \<circ>\<^sub>s \<tau> = \<tau>"
    and "unifier \<tau> (eqs_subst (etype2_subst m \<rho> m' \<rho>' \<rho>'') (pair_eqs m m'))"
  shows "tsubst \<tau> (TEnv (Env m \<rho>)) = tsubst \<tau> (TEnv (Env m' \<rho>'))"
proof -
  let ?\<theta> = "etype2_subst m \<rho> m' \<rho>' \<rho>''"
  let ?f = "\<lambda>A. tsubst \<tau> (tsubst ?\<theta> A)"
  have common: "?f A = ?f A'" if "fmlookup m x = Some A" and "fmlookup m' x = Some A'" for x A A'
  proof -
    have "Upair A A' |\<in>| pair_eqs m m'"
      using that by (auto simp: fmember_pair_eqs)
    then show ?thesis
      using assms(4) by (auto simp: unifier_def fmember_eqs_subst)
  qed
  have "fmmap ?f (m ++\<^sub>f bdiff m' m) = fmmap ?f (m' ++\<^sub>f bdiff m m')"
  proof (rule fmap_ext)
    fix x
    show "fmlookup (fmmap ?f (m ++\<^sub>f bdiff m' m)) x = fmlookup (fmmap ?f (m' ++\<^sub>f bdiff m m')) x"
    proof (cases "fmlookup m x"; cases "fmlookup m' x")
      fix A A'
      assume "fmlookup m x = Some A" and "fmlookup m' x = Some A'"
      then show ?thesis
        using common by (simp add: fmlookup_bdiff fmlookup_dom_iff)
    qed (simp_all add: fmlookup_bdiff fmlookup_dom_iff)
  qed
  then have "fmmap (tsubst \<tau>) (fmmap (tsubst ?\<theta>) m ++\<^sub>f fmmap (tsubst ?\<theta>) (bdiff m' m)) =
      fmmap (tsubst \<tau>) (fmmap (tsubst ?\<theta>) m' ++\<^sub>f fmmap (tsubst ?\<theta>) (bdiff m m'))"
    by (simp add: fmap.map_comp comp_def)
  then have "tsubst \<tau> (tsubst ?\<theta> (TEnv (Env m \<rho>))) = tsubst \<tau> (tsubst ?\<theta> (TEnv (Env m' \<rho>')))"
    using snd_etype2_subst[OF assms(1,2)] by simp
  then have "tsubst (?\<theta> \<circ>\<^sub>s \<tau>) (TEnv (Env m \<rho>)) = tsubst (?\<theta> \<circ>\<^sub>s \<tau>) (TEnv (Env m' \<rho>'))"
    by (simp only: tsubst_scomp)
  then show ?thesis
    by (simp only: assms(3))
qed

lemma utr_unifier:
  assumes "S \<Rrightarrow>\<^sub>u S'" and "unifier \<tau> (fst S')"
  shows "unifier \<tau> (fst S)"
  using assms(1)
proof cases
  case (TvarTvar e \<alpha> \<E> V)
  then show ?thesis
    using assms(2) by simp
next
  case (TvarType e \<alpha> A \<E> V)
  have u: "unifies \<tau> e" and u': "unifier \<tau> (eqs_subst (tsingle \<alpha> A) \<E>)"
    using assms(2) TvarType(2) by simp_all
  have "fst \<tau> \<alpha> = tsubst \<tau> A"
    using u \<open>e = Upair (TVar \<alpha>) A\<close> by simp
  then have "tsingle \<alpha> A \<circ>\<^sub>s \<tau> = \<tau>"
    by (intro scomp_tsingle_absorb) simp
  then have "unifier \<tau> \<E>"
    using u' by (simp add: unifier_eqs_subst_absorb)
  then show ?thesis
    using u TvarType(1) by simp
next
  case (FunFun e A B C D \<E> V)
  then show ?thesis
    using assms(2) by simp
next
  case (EvarEvar e \<rho> \<E> V)
  then show ?thesis
    using assms(2) by simp
next
  case (EvarEtype e \<rho> E \<E> V)
  have u: "unifies \<tau> e" and u': "unifier \<tau> (eqs_subst (esingle \<rho> E) \<E>)"
    using assms(2) EvarEtype(2) by simp_all
  have "snd \<tau> \<rho> = esubst \<tau> E"
    using u \<open>e = Upair (TEnv (Env fmempty \<rho>)) (TEnv E)\<close> by simp
  then have "esingle \<rho> E \<circ>\<^sub>s \<tau> = \<tau>"
    by (intro scomp_esingle_absorb) simp
  then have "unifier \<tau> \<E>"
    using u' by (simp add: unifier_eqs_subst_absorb)
  then show ?thesis
    using u EvarEtype(1) by simp
next
  case (EtypeEtype1 e m \<rho> m' \<E> V)
  have "fmmap (tsubst \<tau>) m = fmmap (tsubst \<tau>) m'"
  proof (rule fmap_ext)
    fix x
    show "fmlookup (fmmap (tsubst \<tau>) m) x = fmlookup (fmmap (tsubst \<tau>) m') x"
    proof (cases "fmlookup m x")
      case None
      then have "x |\<notin>| fmdom m"
        by (rule fmdom_notI)
      then have "x |\<notin>| fmdom m'"
        using \<open>fmdom m = fmdom m'\<close> by simp
      then have "fmlookup m' x = None"
        by (rule fmdom_notD)
      then show ?thesis
        using None by simp
    next
      case (Some A)
      then have "x |\<in>| fmdom m'"
        using \<open>fmdom m = fmdom m'\<close> by (auto intro: fmdomI)
      then obtain A' where A': "fmlookup m' x = Some A'"
        by (auto simp: fmlookup_dom_iff)
      then have "Upair A A' |\<in>| pair_eqs m m'"
        using Some by (auto simp: fmember_pair_eqs)
      then show ?thesis
        using Some A' assms(2) EtypeEtype1 by (auto simp: unifier_def)
    qed
  qed
  then show ?thesis
    using assms(2) EtypeEtype1 by simp
next
  case (EtypeEtype2 e m \<rho> m' \<rho>' \<E> \<rho>'' V)
  let ?\<theta> = "etype2_subst m \<rho> m' \<rho>' \<rho>''"
  have u: "unifier \<tau> (eqs_subst ?\<theta> \<E> |\<union>| eqs_subst ?\<theta> (pair_eqs m m') |\<union>|
      {|Upair (var_ty (Inr \<rho>)) (vimg ?\<theta> (Inr \<rho>)), Upair (var_ty (Inr \<rho>')) (vimg ?\<theta> (Inr \<rho>'))|})"
    using assms(2) EtypeEtype2 by (simp add: etype2_eqs_vimg)
  have absorb: "?\<theta> \<circ>\<^sub>s \<tau> = \<tau>"
  proof (rule scomp_absorb)
    fix v
    assume "v \<in> sdom ?\<theta>"
    then have "v = Inr \<rho> \<or> v = Inr \<rho>'"
      using sdom_etype2_subst by blast
    then show "tsubst \<tau> (vimg ?\<theta> v) = vimg \<tau> v"
      using u by auto
  qed
  have uE: "unifier \<tau> (eqs_subst ?\<theta> \<E>)"
    using u by (rule unifier_mono) auto
  have uP: "unifier \<tau> (eqs_subst ?\<theta> (pair_eqs m m'))"
    using u by (rule unifier_mono) auto
  have "unifier \<tau> \<E>"
    using uE unfolding unifier_eqs_subst_absorb[OF absorb] .
  moreover have "tsubst \<tau> (TEnv (Env m \<rho>)) = tsubst \<tau> (TEnv (Env m' \<rho>'))"
    using \<open>etype2_cond m \<rho> m' \<rho>'\<close> \<open>\<rho> \<noteq> \<rho>'\<close> absorb uP by (rule etype2_displayed)
  then have "unifies \<tau> e"
    using \<open>e = Upair (TEnv (Env m \<rho>)) (TEnv (Env m' \<rho>'))\<close> by simp
  ultimately show ?thesis
    using EtypeEtype2(1) by simp
qed

theorem Lemma_5_12: "(\<E>\<^sub>1, V\<^sub>1) \<Rrightarrow>\<^sub>u (\<E>\<^sub>2, V\<^sub>2) \<Longrightarrow> \<U> \<E>\<^sub>2 \<subseteq> \<U> \<E>\<^sub>1"
  by (auto simp: unifiers_def dest: utr_unifier)

lemma utr_steps_unifier: "S \<Rrightarrow>\<^sub>u\<^sup>* S' \<Longrightarrow> unifier \<tau> (fst S') \<Longrightarrow> unifier \<tau> (fst S)"
  by (induction rule: rtranclp_induct) (auto dest: utr_unifier)

subsection \<open>Lemma 5.13 and Corollary 5.14: irreducible sets of equations\<close>

text \<open>The forms (a)--(d) of Lemma 5.13.  In (d) the two sides are split as in
  Tr Etype Etype2, with \<open>x\<^sub>1,\<dots>,x\<^sub>p\<close> the variables bound on both sides (note E7), and one of
  the PVar conditions or occurs conditions fails.\<close>

definition form_a :: "teq \<Rightarrow> bool" where
  "form_a e \<longleftrightarrow> (\<exists>\<alpha> A. e = Upair (TVar \<alpha>) A \<and> Inl \<alpha> \<in> ftv A \<and> A \<noteq> TVar \<alpha>)"

definition form_b :: "teq \<Rightarrow> bool" where
  "form_b e \<longleftrightarrow> (\<exists>E B C. e = Upair (TEnv E) (B \<rightarrow> C))"

definition form_c :: "teq \<Rightarrow> bool" where
  "form_c e \<longleftrightarrow> (\<exists>m m' \<rho>. e = Upair (TEnv (Env m \<rho>)) (TEnv (Env m' \<rho>)) \<and> fmdom m \<noteq> fmdom m')"

definition form_d :: "teq \<Rightarrow> bool" where
  "form_d e \<longleftrightarrow> (\<exists>m \<rho> m' \<rho>'. e = Upair (TEnv (Env m \<rho>)) (TEnv (Env m' \<rho>')) \<and> \<rho> \<noteq> \<rho>' \<and>
     \<not> etype2_cond m \<rho> m' \<rho>')"

lemma normal_utr_step:
  assumes "normal (\<Rrightarrow>\<^sub>u) (\<E>, V)" and "e |\<in>| \<E>" and "(finsert e (\<E> |-| {|e|}), V) \<Rrightarrow>\<^sub>u S'"
  shows False
proof -
  have "finsert e (\<E> |-| {|e|}) = \<E>"
    using assms(2) by auto
  then show False
    using assms(1,3) by (auto dest: normalD)
qed

lemma normal_tvar_form:
  assumes "normal (\<Rrightarrow>\<^sub>u) (\<E>, V)" and "Upair (TVar \<alpha>) A |\<in>| \<E>" and "\<not> eq_solved \<E> (Upair (TVar \<alpha>) A)"
  shows "form_a (Upair (TVar \<alpha>) A)"
proof -
  let ?e = "Upair (TVar \<alpha>) A"
  have \<E>: "finsert ?e (\<E> |-| {|?e|}) = \<E>"
    using assms(2) by auto
  have "Inl \<alpha> \<in> ftv A"
  proof (rule ccontr)
    assume "Inl \<alpha> \<notin> ftv A"
    then have "(finsert ?e (\<E> |-| {|?e|}), V) \<Rrightarrow>\<^sub>u
        (finsert ?e (eqs_subst (tsingle \<alpha> A) (\<E> |-| {|?e|})), V)"
      using assms(3) \<E> by (intro utr.TvarType) simp_all
    then show False
      using assms(1,2) by (rule normal_utr_step[rotated 2])
  qed
  moreover have "A \<noteq> TVar \<alpha>"
  proof
    assume "A = TVar \<alpha>"
    then have "(finsert ?e (\<E> |-| {|?e|}), V) \<Rrightarrow>\<^sub>u (\<E> |-| {|?e|}, V)"
      by (intro utr.TvarTvar) simp_all
    then show False
      using assms(1,2) by (rule normal_utr_step[rotated 2])
  qed
  ultimately show ?thesis
    by (auto simp: form_a_def)
qed

lemma normal_env_form:
  assumes "normal (\<Rrightarrow>\<^sub>u) (\<E>, V)" and "e |\<in>| \<E>" and "\<not> eq_solved \<E> e"
    and e: "e = Upair (TEnv (Env m \<rho>)) (TEnv (Env m' \<rho>'))"
  shows "form_c e \<or> form_d e"
proof (cases "\<rho> = \<rho>'")
  case True
  have "fmdom m \<noteq> fmdom m'"
  proof
    assume "fmdom m = fmdom m'"
    then have "(finsert e (\<E> |-| {|e|}), V) \<Rrightarrow>\<^sub>u ((\<E> |-| {|e|}) |\<union>| pair_eqs m m', V)"
      using e True by (intro utr.EtypeEtype1[of e m \<rho> m']) simp_all
    then show False
      using assms(1,2) by (rule normal_utr_step[rotated 2])
  qed
  then show ?thesis
    using True e by (auto simp: form_c_def)
next
  case False
  have "\<not> etype2_cond m \<rho> m' \<rho>'"
  proof
    assume cond: "etype2_cond m \<rho> m' \<rho>'"
    obtain \<rho>'' where fresh: "Inr \<rho>'' |\<notin>| V" and pv: "pvar \<rho>'' = pvar \<rho> |\<union>| pvar \<rho>'"
      using fresh_evar by blast
    have \<E>: "finsert e (\<E> |-| {|e|}) = \<E>"
      using assms(2) by auto
    have "(finsert e (\<E> |-| {|e|}), V) \<Rrightarrow>\<^sub>u
        (eqs_subst (etype2_subst m \<rho> m' \<rho>' \<rho>'') (\<E> |-| {|e|}) |\<union>| etype2_eqs m \<rho> m' \<rho>' \<rho>'',
         finsert (Inr \<rho>'') V)"
      using e assms(3) \<E> False fresh pv cond by (intro utr.EtypeEtype2) simp_all
    then show False
      using assms(1,2) by (rule normal_utr_step[rotated 2])
  qed
  then show ?thesis
    using False e by (auto simp: form_d_def)
qed

theorem Lemma_5_13:
  assumes "normal (\<Rrightarrow>\<^sub>u) (\<E>, V)" and "e |\<in>| \<E>" and "\<not> eq_solved \<E> e"
  shows "form_a e \<or> form_b e \<or> form_c e \<or> form_d e"
proof -
  obtain L R where e: "e = Upair L R"
    by (cases e)
  have e': "e = Upair R L"
    using e by auto
  have tvar: "form_a e" if "e = Upair (TVar \<alpha>) A" for \<alpha> A
    using normal_tvar_form[of \<E> V \<alpha> A] assms that by simp
  show ?thesis
  proof (cases L)
    case (TVar \<alpha>)
    then show ?thesis
      using tvar e by blast
  next
    case (TEnv E)
    show ?thesis
    proof (cases R)
      case (TVar \<alpha>)
      then show ?thesis
        using tvar e' by blast
    next
      case (TEnv E')
      obtain m \<rho> m' \<rho>' where "E = Env m \<rho>" and "E' = Env m' \<rho>'"
        by (cases E; cases E')
      then show ?thesis
        using normal_env_form[OF assms] e TEnv \<open>L = TEnv E\<close> by blast
    next
      case (TFun B C)
      then show ?thesis
        using e TEnv by (auto simp: form_b_def)
    qed
  next
    case (TFun A B)
    show ?thesis
    proof (cases R)
      case (TVar \<alpha>)
      then show ?thesis
        using tvar e' by blast
    next
      case (TEnv E)
      then show ?thesis
        using e' TFun by (auto simp: form_b_def)
    next
      case (TFun C D)
      have "(finsert e (\<E> |-| {|e|}), V) \<Rrightarrow>\<^sub>u ((\<E> |-| {|e|}) |\<union>| {|Upair A C, Upair B D|}, V)"
        using e \<open>L = A \<rightarrow> B\<close> TFun by (intro utr.FunFun) simp_all
      then show ?thesis
        using assms(1,2) by (auto dest: normal_utr_step)
    qed
  qed
qed

text \<open>None of the forms (a)--(d) is unifiable.\<close>

lemma form_a_not_unifies:
  assumes "valid_subst \<theta>" and "valid_eq e" and "form_a e"
  shows "\<not> unifies \<theta> e"
proof
  assume u: "unifies \<theta> e"
  obtain \<alpha> A where e: "e = Upair (TVar \<alpha>) A" and "Inl \<alpha> \<in> ftv A" and "A \<noteq> TVar \<alpha>"
    using assms(3) by (auto simp: form_a_def)
  moreover have "valid_ty A"
    using assms(2) e by simp
  ultimately have "ty_length (fst \<theta> \<alpha>) < ty_length (tsubst \<theta> A)"
    using assms(1) by (intro length_tvar_less)
  moreover have "fst \<theta> \<alpha> = tsubst \<theta> A"
    using u e by simp
  ultimately show False
    by simp
qed

lemma form_b_not_unifies: "form_b e \<Longrightarrow> \<not> unifies \<theta> e"
  by (auto simp: form_b_def)

lemma form_c_not_unifies:
  assumes "valid_subst \<theta>" and "valid_eq e" and "form_c e"
  shows "\<not> unifies \<theta> e"
proof
  assume u: "unifies \<theta> e"
  obtain m m' \<rho> where e: "e = Upair (TEnv (Env m \<rho>)) (TEnv (Env m' \<rho>))" and ne: "fmdom m \<noteq> fmdom m'"
    using assms(3) by (auto simp: form_c_def)
  have "esubst \<theta> (Env m \<rho>) = esubst \<theta> (Env m' \<rho>)"
    using u e by simp
  then have "edom (esubst \<theta> (Env m \<rho>)) = edom (esubst \<theta> (Env m' \<rho>))"
    by simp
  then have eq: "fmdom m |\<union>| edom (snd \<theta> \<rho>) = fmdom m' |\<union>| edom (snd \<theta> \<rho>)"
    by (simp add: edom_esubst)
  have d: "x |\<notin>| edom (snd \<theta> \<rho>)" if "x |\<in>| pvar \<rho>" for x
    using valid_substD(3)[OF assms(1), of \<rho>] that by auto
  have s: "fmdom m |\<subseteq>| pvar \<rho>" "fmdom m' |\<subseteq>| pvar \<rho>"
    using assms(2) e by auto
  have "fmdom m = fmdom m'"
  proof (rule fset_eqI)
    fix x
    show "x |\<in>| fmdom m \<longleftrightarrow> x |\<in>| fmdom m'"
    proof
      assume x: "x |\<in>| fmdom m"
      then have "x |\<in>| fmdom m' |\<union>| edom (snd \<theta> \<rho>)"
        using eq by (metis funionI1)
      then show "x |\<in>| fmdom m'"
        using d[of x] s(1) x by auto
    next
      assume x: "x |\<in>| fmdom m'"
      then have "x |\<in>| fmdom m |\<union>| edom (snd \<theta> \<rho>)"
        using eq by (metis funionI1)
      then show "x |\<in>| fmdom m"
        using d[of x] s(2) x by auto
    qed
  qed
  with ne show False ..
qed

text \<open>In an equation \<open>{x\<^sub>i:A\<^sub>i}{y\<^sub>j:B\<^sub>j}\<rho> \<overset>?= {x\<^sub>i:A'\<^sub>i}{z\<^sub>k:C\<^sub>k}\<rho>'\<close> unified by \<open>\<theta>\<close>, the environment
  type \<open>\<rho>\<^sup>\<theta>\<close> binds \<open>z\<^sub>k\<close> to \<open>C\<^sub>k\<^sup>\<theta>\<close> (the proof of Lemma 5.13 (d)).\<close>

lemma unifies_env_right:
  assumes "valid_subst \<theta>" and "valid_env (Env m' \<rho>')"
    and "esubst \<theta> (Env m \<rho>) = esubst \<theta> (Env m' \<rho>')" and "fmlookup (bdiff m' m) z = Some C"
  shows "elookup (snd \<theta> \<rho>) z = Some (tsubst \<theta> C)"
proof -
  have z: "fmlookup m' z = Some C" and zm: "z |\<notin>| fmdom m"
    using bdiff_SomeD[OF assms(4)] by simp_all
  have "elookup (esubst \<theta> (Env m' \<rho>')) z = Some (tsubst \<theta> C)"
    using elookup_esubst_valid[OF assms(1,2)] z by simp
  then have *: "elookup (esubst \<theta> (Env m \<rho>)) z = Some (tsubst \<theta> C)"
    using assms(3) by simp
  have "fmlookup m z = None"
    using zm by (simp add: fmdom_notD)
  then show ?thesis
    using * by (simp add: elookup_esubst split: if_splits)
qed

lemma form_d_not_unifies:
  assumes "valid_subst \<theta>" and "valid_eq e" and "form_d e"
  shows "\<not> unifies \<theta> e"
proof
  assume u: "unifies \<theta> e"
  obtain m \<rho> m' \<rho>' where e: "e = Upair (TEnv (Env m \<rho>)) (TEnv (Env m' \<rho>'))"
    and nc: "\<not> etype2_cond m \<rho> m' \<rho>'"
    using assms(3) by (auto simp: form_d_def)
  have vL: "valid_env (Env m \<rho>)" and vR: "valid_env (Env m' \<rho>')"
    using assms(2) e by auto
  have eq: "esubst \<theta> (Env m \<rho>) = esubst \<theta> (Env m' \<rho>')"
    using u e by simp
  have zC: "elookup (snd \<theta> \<rho>) z = Some (tsubst \<theta> C)" if "fmlookup (bdiff m' m) z = Some C" for z C
    using assms(1) vR eq that by (rule unifies_env_right)
  have yB: "elookup (snd \<theta> \<rho>') y = Some (tsubst \<theta> B)" if "fmlookup (bdiff m m') y = Some B" for y B
    using assms(1) vL eq[symmetric] that by (rule unifies_env_right)
  have C_valid: "valid_ty C" if "fmlookup (bdiff m' m) z = Some C" for z C
    using vR bdiff_SomeD[OF that] by auto
  have B_valid: "valid_ty B" if "fmlookup (bdiff m m') y = Some B" for y B
    using vL bdiff_SomeD[OF that] by auto
  text \<open>\<open>length(\<rho>\<^sup>\<theta>) > length(C\<^sub>k\<^sup>\<theta>)\<close>, and \<open>length(C\<^sub>k\<^sup>\<theta>) \<ge> length(\<rho>'\<^sup>\<theta>)\<close> if \<open>\<rho>' \<in> ftv(C\<^sub>k)\<close>.\<close>
  have lenC: "ty_length (tsubst \<theta> C) < env_length (snd \<theta> \<rho>)" if "fmlookup (bdiff m' m) z = Some C" for z C
    using zC[OF that] by (rule elookup_length_less)
  have lenB: "ty_length (tsubst \<theta> B) < env_length (snd \<theta> \<rho>')" if "fmlookup (bdiff m m') y = Some B" for y B
    using yB[OF that] by (rule elookup_length_less)
  have occ: "env_length (snd \<theta> \<sigma>) \<le> ty_length (tsubst \<theta> A)" if "valid_ty A" and "Inr \<sigma> \<in> ftv A" for A \<sigma>
    using length_vimg_le[OF assms(1) that] by simp
  have "etype2_cond m \<rho> m' \<rho>'"
    unfolding etype2_cond_def
  proof (intro conjI)
    show "pvar \<rho> |\<inter>| fmdom (bdiff m' m) = {||}"
    proof (rule ccontr)
      assume "pvar \<rho> |\<inter>| fmdom (bdiff m' m) \<noteq> {||}"
      then obtain z where zp: "z |\<in>| pvar \<rho>" and zd: "z |\<in>| fmdom (bdiff m' m)"
        by blast
      from zd obtain C where C: "fmlookup (bdiff m' m) z = Some C"
        by (auto simp: fmlookup_dom_iff simp del: fmdom_bdiff)
      have "z |\<in>| edom (snd \<theta> \<rho>)"
        using zC[OF C] by (cases "snd \<theta> \<rho>") (auto intro: fmdomI)
      then show False
        using valid_substD(3)[OF assms(1), of \<rho>] zp by auto
    qed
    show "pvar \<rho>' |\<inter>| fmdom (bdiff m m') = {||}"
    proof (rule ccontr)
      assume "pvar \<rho>' |\<inter>| fmdom (bdiff m m') \<noteq> {||}"
      then obtain y where yp: "y |\<in>| pvar \<rho>'" and yd: "y |\<in>| fmdom (bdiff m m')"
        by blast
      from yd obtain B where B: "fmlookup (bdiff m m') y = Some B"
        by (auto simp: fmlookup_dom_iff simp del: fmdom_bdiff)
      have "y |\<in>| edom (snd \<theta> \<rho>')"
        using yB[OF B] by (cases "snd \<theta> \<rho>'") (auto intro: fmdomI)
      then show False
        using valid_substD(3)[OF assms(1), of \<rho>'] yp by auto
    qed
    show "\<forall>z C. fmlookup (bdiff m' m) z = Some C \<longrightarrow> Inr \<rho> \<notin> ftv C"
    proof (intro allI impI notI)
      fix z C
      assume z: "fmlookup (bdiff m' m) z = Some C" and "Inr \<rho> \<in> ftv C"
      then have "env_length (snd \<theta> \<rho>) \<le> ty_length (tsubst \<theta> C)"
        using occ C_valid by blast
      then show False
        using lenC[OF z] by simp
    qed
    show "\<forall>y B. fmlookup (bdiff m m') y = Some B \<longrightarrow> Inr \<rho>' \<notin> ftv B"
    proof (intro allI impI notI)
      fix y B
      assume y: "fmlookup (bdiff m m') y = Some B" and "Inr \<rho>' \<in> ftv B"
      then have "env_length (snd \<theta> \<rho>') \<le> ty_length (tsubst \<theta> B)"
        using occ B_valid by blast
      then show False
        using lenB[OF y] by simp
    qed
    show "(\<forall>y B. fmlookup (bdiff m m') y = Some B \<longrightarrow> Inr \<rho> \<notin> ftv B) \<or>
        (\<forall>z C. fmlookup (bdiff m' m) z = Some C \<longrightarrow> Inr \<rho>' \<notin> ftv C)"
    proof (rule ccontr)
      assume "\<not> ((\<forall>y B. fmlookup (bdiff m m') y = Some B \<longrightarrow> Inr \<rho> \<notin> ftv B) \<or>
          (\<forall>z C. fmlookup (bdiff m' m) z = Some C \<longrightarrow> Inr \<rho>' \<notin> ftv C))"
      then obtain y B z C where y: "fmlookup (bdiff m m') y = Some B" and \<rho>B: "Inr \<rho> \<in> ftv B"
        and z: "fmlookup (bdiff m' m) z = Some C" and \<rho>'C: "Inr \<rho>' \<in> ftv C"
        by blast
      have "env_length (snd \<theta> \<rho>) \<le> ty_length (tsubst \<theta> B)"
        using occ B_valid y \<rho>B by blast
      moreover have "ty_length (tsubst \<theta> B) < env_length (snd \<theta> \<rho>')"
        using lenB[OF y] .
      moreover have "env_length (snd \<theta> \<rho>') \<le> ty_length (tsubst \<theta> C)"
        using occ C_valid z \<rho>'C by blast
      moreover have "ty_length (tsubst \<theta> C) < env_length (snd \<theta> \<rho>)"
        using lenC[OF z] .
      ultimately show False
        by linarith
    qed
  qed
  with nc show False ..
qed

lemmas Lemma_5_13_not_unifiable = form_a_not_unifies form_b_not_unifies form_c_not_unifies form_d_not_unifies

corollary Corollary_5_14:
  assumes "normal (\<Rrightarrow>\<^sub>u) (\<E>\<^sub>0, V\<^sub>0)" and "valid_eqs \<E>\<^sub>0" and "unifier \<theta> \<E>\<^sub>0"
  shows "solved \<E>\<^sub>0"
  unfolding solved_def
proof (intro allI impI)
  fix e
  assume e: "e |\<in>| \<E>\<^sub>0"
  show "eq_solved \<E>\<^sub>0 e"
  proof (rule ccontr)
    assume "\<not> eq_solved \<E>\<^sub>0 e"
    then have "form_a e \<or> form_b e \<or> form_c e \<or> form_d e"
      using assms(1) e by (rule Lemma_5_13[rotated 2])
    moreover have "valid_subst \<theta>" and "valid_eq e" and "unifies \<theta> e"
      using assms(2,3) e by (auto simp: unifier_def valid_eqs_def)
    ultimately show False
      using form_a_not_unifies form_b_not_unifies form_c_not_unifies form_d_not_unifies by blast
  qed
qed

subsection \<open>Lemmas 5.15 and 5.16\<close>

lemma represents_solved_in:
  assumes "represents \<sigma> \<E>"
  obtains ch where "\<And>e. e |\<in>| \<E> \<Longrightarrow> e = Upair (var_ty (fst (ch e))) (snd (ch e))"
    and "\<And>e. e |\<in>| \<E> \<Longrightarrow> solved_in \<E> (fst (ch e)) (snd (ch e))"
    and "\<And>e. e |\<in>| \<E> \<Longrightarrow> vimg \<sigma> (fst (ch e)) = snd (ch e)"
    and "\<And>v. (\<And>e. e |\<in>| \<E> \<Longrightarrow> fst (ch e) \<noteq> v) \<Longrightarrow> vimg \<sigma> v = var_ty v"
proof -
  from assms obtain ch where
    1: "\<forall>e. e |\<in>| \<E> \<longrightarrow> e = Upair (var_ty (fst (ch e))) (snd (ch e)) \<and>
        solved_in \<E> (fst (ch e)) (snd (ch e)) \<and> vimg \<sigma> (fst (ch e)) = snd (ch e)"
    and 2: "\<forall>v. (\<forall>e. e |\<in>| \<E> \<longrightarrow> fst (ch e) \<noteq> v) \<longrightarrow> vimg \<sigma> v = var_ty v"
    unfolding represents_def by blast
  show ?thesis
  proof (rule that)
    show "e = Upair (var_ty (fst (ch e))) (snd (ch e))" if "e |\<in>| \<E>" for e
      using 1 that by blast
    show "solved_in \<E> (fst (ch e)) (snd (ch e))" if "e |\<in>| \<E>" for e
      using 1 that by blast
    show "vimg \<sigma> (fst (ch e)) = snd (ch e)" if "e |\<in>| \<E>" for e
      using 1 that by blast
    show "vimg \<sigma> v = var_ty v" if "\<And>e. e |\<in>| \<E> \<Longrightarrow> fst (ch e) \<noteq> v" for v
      using 2 that by blast
  qed
qed

lemma represents_sdom:
  assumes "represents \<sigma> \<E>" and "v \<in> sdom \<sigma>"
  obtains T where "solved_in \<E> v T" and "vimg \<sigma> v = T"
proof -
  from assms(1) obtain ch where
    1: "\<forall>e. e |\<in>| \<E> \<longrightarrow> e = Upair (var_ty (fst (ch e))) (snd (ch e)) \<and>
        solved_in \<E> (fst (ch e)) (snd (ch e)) \<and> vimg \<sigma> (fst (ch e)) = snd (ch e)"
    and 2: "\<forall>v. (\<forall>e. e |\<in>| \<E> \<longrightarrow> fst (ch e) \<noteq> v) \<longrightarrow> vimg \<sigma> v = var_ty v"
    unfolding represents_def by blast
  have "\<exists>e. e |\<in>| \<E> \<and> fst (ch e) = v"
  proof (rule ccontr)
    assume "\<nexists>e. e |\<in>| \<E> \<and> fst (ch e) = v"
    then have "vimg \<sigma> v = var_ty v"
      using 2 by blast
    then show False
      using assms(2) by (simp add: in_sdom_vimg)
  qed
  then obtain e where "e |\<in>| \<E>" and "fst (ch e) = v"
    by blast
  then show ?thesis
    using 1 that by blast
qed

lemma represents_valid:
  assumes "represents \<sigma> \<E>"
  shows "valid_subst \<sigma>"
proof -
  have img: "valid_ty (vimg \<sigma> v) \<and> (\<forall>\<rho>. v = Inr \<rho> \<longrightarrow> edom (snd \<sigma> \<rho>) |\<inter>| pvar \<rho> = {||} \<and>
      pvar \<rho> |\<subseteq>| pvar (erow (snd \<sigma> \<rho>)))" for v
  proof (cases "v \<in> sdom \<sigma>")
    case True
    obtain T where s: "solved_in \<E> v T" and T: "vimg \<sigma> v = T"
      using assms True by (rule represents_sdom)
    have vv: "valid_vsubst v T"
      using s by (rule solved_inD)
    show ?thesis
    proof (cases v)
      case (Inl \<alpha>)
      then show ?thesis
        using vv T by simp
    next
      case (Inr \<rho>)
      then obtain E where "T = TEnv E" and "valid_subst (esingle \<rho> E)"
        using vv by (auto simp: valid_vsubst_Inr)
      then show ?thesis
        using T Inr by (auto simp: valid_esingle_iff)
    qed
  next
    case False
    then have "vimg \<sigma> v = var_ty v"
      by (simp add: in_sdom_vimg)
    then show ?thesis
      by (cases v) auto
  qed
  have "sdom \<sigma> \<subseteq> eqs_vars \<E>"
  proof
    fix v
    assume v: "v \<in> sdom \<sigma>"
    obtain T where "solved_in \<E> v T" and "vimg \<sigma> v = T"
      using assms v by (rule represents_sdom)
    then show "v \<in> eqs_vars \<E>"
      by (auto simp: solved_in_def intro: eqs_varsI)
  qed
  then have "finite (sdom \<sigma>)"
    using finite_eqs_vars by (rule finite_subset)
  moreover have "valid_ty (fst \<sigma> \<alpha>)" for \<alpha>
    using img[of "Inl \<alpha>"] by simp
  moreover have "valid_env (snd \<sigma> \<rho>) \<and> edom (snd \<sigma> \<rho>) |\<inter>| pvar \<rho> = {||} \<and>
      pvar \<rho> |\<subseteq>| pvar (erow (snd \<sigma> \<rho>))" for \<rho>
    using img[of "Inr \<rho>"] by (simp del: valid_env_iff)
  ultimately show ?thesis
    by (simp add: valid_subst_def del: valid_env_iff)
qed

lemma represents_unifier:
  assumes "represents \<sigma> \<E>"
  shows "unifier \<sigma> \<E>"
proof -
  from assms obtain ch where
    1: "\<forall>e. e |\<in>| \<E> \<longrightarrow> e = Upair (var_ty (fst (ch e))) (snd (ch e)) \<and>
        solved_in \<E> (fst (ch e)) (snd (ch e)) \<and> vimg \<sigma> (fst (ch e)) = snd (ch e)"
    and 2: "\<forall>v. (\<forall>e. e |\<in>| \<E> \<longrightarrow> fst (ch e) \<noteq> v) \<longrightarrow> vimg \<sigma> v = var_ty v"
    unfolding represents_def by blast
  have eq: "e = Upair (var_ty (fst (ch e))) (snd (ch e))" if "e |\<in>| \<E>" for e
    using 1 that by blast
  have sv: "solved_in \<E> (fst (ch e)) (snd (ch e))" if "e |\<in>| \<E>" for e
    using 1 that by blast
  have img: "vimg \<sigma> (fst (ch e)) = snd (ch e)" if "e |\<in>| \<E>" for e
    using 1 that by blast
  have "unifies \<sigma> e" if e: "e |\<in>| \<E>" for e
  proof -
    let ?v = "fst (ch e)" and ?T = "snd (ch e)"
    text \<open>No variable of \<open>T\<close> is chosen: it would occur only in its own equation, which is \<open>e\<close>.\<close>
    have fixed: "vimg \<sigma> w = var_ty w" if w: "w \<in> ftv ?T" for w
    proof -
      have "w \<in> eq_vars e"
        using w eq[OF e] by (metis UnI2 eq_vars_Upair)
      have "fst (ch e') \<noteq> w" if e': "e' |\<in>| \<E>" for e'
      proof
        assume w': "fst (ch e') = w"
        have "e = Upair (var_ty (fst (ch e'))) (snd (ch e'))"
          using solved_in_occurs[OF sv[OF e'] e] \<open>w \<in> eq_vars e\<close> w' by simp
        then have "e = e'"
          using eq[OF e'] by simp
        then have "w = ?v"
          using w' by simp
        then show False
          using w sv[OF e] by (auto simp: solved_in_def)
      qed
      then show ?thesis
        using 2 by blast
    qed
    have "sdom \<sigma> \<inter> ftv ?T = {}"
      using fixed by (auto simp: in_sdom_vimg)
    then have "tsubst \<sigma> ?T = ?T"
      by (rule tsubst_idle)
    moreover have "tsubst \<sigma> (var_ty ?v) = ?T"
      using img[OF e] by simp
    ultimately show ?thesis
      using eq[OF e] by (metis unifies_Upair)
  qed
  then show ?thesis
    using represents_valid[OF assms] by (simp add: unifier_def)
qed

lemma represents_absorb:
  assumes "represents \<sigma> \<E>" and "unifier \<theta> \<E>"
  shows "\<sigma> \<circ>\<^sub>s \<theta> = \<theta>"
proof (rule scomp_absorb)
  fix v
  assume v: "v \<in> sdom \<sigma>"
  obtain T where s: "solved_in \<E> v T" and T: "vimg \<sigma> v = T"
    using assms(1) v by (rule represents_sdom)
  have "unifies \<theta> (Upair (var_ty v) T)"
    using assms(2) s by (auto simp: unifier_def solved_in_def)
  then show "tsubst \<theta> (vimg \<sigma> v) = vimg \<theta> v"
    using T by simp
qed

text \<open>The remark after Definition 5.9: a represented substitution is idempotent.\<close>

lemma represents_idem:
  assumes "represents \<sigma> \<E>"
  shows "\<sigma> \<circ>\<^sub>s \<sigma> = \<sigma>"
  using assms represents_unifier[OF assms] by (rule represents_absorb)

theorem Lemma_5_15:
  assumes "solved \<E>\<^sub>0" and "represents \<sigma> \<E>\<^sub>0"
  shows "mgu \<sigma> \<E>\<^sub>0"
  unfolding mgu_def more_general_def
  using represents_unifier[OF assms(2)] represents_absorb[OF assms(2)] unifier_valid by metis

text \<open>Every solved set of equations represents a substitution.\<close>

lemma represents_exists:
  assumes "solved \<E>"
  shows "\<exists>\<sigma>. represents \<sigma> \<E>"
proof -
  have "\<forall>e \<in> fset \<E>. \<exists>vT. e = Upair (var_ty (fst vT)) (snd vT) \<and> solved_in \<E> (fst vT) (snd vT)"
    using assms by (auto simp: solved_def eq_solved_def)
  then obtain ch where ch: "\<And>e. e |\<in>| \<E> \<Longrightarrow>
      e = Upair (var_ty (fst (ch e))) (snd (ch e)) \<and> solved_in \<E> (fst (ch e)) (snd (ch e))"
    by metis
  define img where "img v = (if \<exists>e. e |\<in>| \<E> \<and> fst (ch e) = v
      then snd (ch (SOME e. e |\<in>| \<E> \<and> fst (ch e) = v)) else var_ty v)" for v
  define \<sigma> :: subst where "\<sigma> = (\<lambda>\<alpha>. img (Inl \<alpha>), \<lambda>\<rho>. case img (Inr \<rho>) of TEnv E \<Rightarrow> E | _ \<Rightarrow> Env fmempty \<rho>)"
  have uniq: "e' = e" if "e |\<in>| \<E>" and "e' |\<in>| \<E>" and "fst (ch e') = fst (ch e)" for e e'
  proof -
    have e'_eq: "e' = Upair (var_ty (fst (ch e'))) (snd (ch e'))"
      and e_eq: "e = Upair (var_ty (fst (ch e))) (snd (ch e))"
      and s: "solved_in \<E> (fst (ch e)) (snd (ch e))"
      using ch[OF that(2)] ch[OF that(1)] by blast+
    have "fst (ch e) \<in> eq_vars e'"
      by (subst e'_eq) (simp add: that(3))
    then have "e' = Upair (var_ty (fst (ch e))) (snd (ch e))"
      using solved_in_occurs[OF s that(2)] by blast
    then show ?thesis
      using e_eq by (rule trans[OF _ sym])
  qed
  have img_ch: "img (fst (ch e)) = snd (ch e)" if e: "e |\<in>| \<E>" for e
  proof -
    have ex: "\<exists>e'. e' |\<in>| \<E> \<and> fst (ch e') = fst (ch e)"
      using e by blast
    then have "(SOME e'. e' |\<in>| \<E> \<and> fst (ch e') = fst (ch e)) |\<in>| \<E> \<and>
        fst (ch (SOME e'. e' |\<in>| \<E> \<and> fst (ch e') = fst (ch e))) = fst (ch e)"
      by (rule someI_ex)
    then have "(SOME e'. e' |\<in>| \<E> \<and> fst (ch e') = fst (ch e)) = e"
      using uniq e by blast
    then show ?thesis
      using ex by (simp add: img_def)
  qed
  have img_TEnv: "\<exists>E. img (Inr \<rho>) = TEnv E" for \<rho>
  proof (cases "\<exists>e. e |\<in>| \<E> \<and> fst (ch e) = Inr \<rho>")
    case True
    then obtain e where e: "e |\<in>| \<E>" and v: "fst (ch e) = Inr \<rho>"
      by blast
    then have "valid_vsubst (Inr \<rho>) (snd (ch e))"
      using ch[OF e] by (auto dest: solved_inD)
    then show ?thesis
      using img_ch[OF e] v by (auto simp: valid_vsubst_Inr)
  next
    case False
    have "img (Inr \<rho>) = var_ty (Inr \<rho>)"
      unfolding img_def using False by (rule if_not_P)
    then show ?thesis
      by simp
  qed
  have vimg_\<sigma>: "vimg \<sigma> v = img v" for v
  proof (cases v)
    case (Inl \<alpha>)
    then show ?thesis
      by (simp add: \<sigma>_def)
  next
    case (Inr \<rho>)
    then show ?thesis
      using img_TEnv[of \<rho>] by (auto simp: \<sigma>_def)
  qed
  have "represents \<sigma> \<E>"
    unfolding represents_def
  proof (intro exI[of _ ch] conjI allI impI)
    fix e
    assume e: "e |\<in>| \<E>"
    show "e = Upair (var_ty (fst (ch e))) (snd (ch e))" and "solved_in \<E> (fst (ch e)) (snd (ch e))"
      using ch[OF e] by simp_all
    show "vimg \<sigma> (fst (ch e)) = snd (ch e)"
      using img_ch[OF e] vimg_\<sigma> by simp
  next
    fix v
    assume "\<forall>e. e |\<in>| \<E> \<longrightarrow> fst (ch e) \<noteq> v"
    then show "vimg \<sigma> v = var_ty v"
      by (auto simp: vimg_\<sigma> img_def)
  qed
  then show ?thesis
    by blast
qed

theorem Lemma_5_16:
  assumes "(\<E>, V) \<Rrightarrow>\<^sub>u\<^sup>* (\<E>\<^sub>0, V\<^sub>0)" and "solved \<E>\<^sub>0" and "represents \<sigma> \<E>\<^sub>0"
  shows "unifier \<sigma> \<E>"
  using utr_steps_unifier[OF assms(1)] represents_unifier[OF assms(3)] by simp

subsection \<open>Definition 5.17: the length of a set of type equations\<close>

definition eq_length :: "teq \<Rightarrow> nat" where
  "eq_length e = (THE n. \<exists>A B. e = Upair A B \<and> n = ty_length A * ty_length B)"

lemma eq_length_Upair [simp]: "eq_length (Upair A B) = ty_length A * ty_length B"
  unfolding eq_length_def by (rule the_equality) (auto simp: mult.commute)

definition eqs_length :: "teqs \<Rightarrow> nat" where
  "eqs_length \<E> = (\<Sum>e \<in> fset \<E>. eq_length e)"

lemmas Definition_5_17 = eqs_length_def eq_length_Upair

lemma eq_length_pos: "0 < eq_length e"
  by (cases e) (simp add: ty_length_pos)

lemma eqs_length_finsert: "e |\<notin>| \<E> \<Longrightarrow> eqs_length (finsert e \<E>) = eq_length e + eqs_length \<E>"
  by (simp add: eqs_length_def)

lemma eqs_length_funion_le: "eqs_length (\<E> |\<union>| \<E>') \<le> eqs_length \<E> + eqs_length \<E>'"
proof -
  have "sum eq_length (fset \<E> \<union> fset \<E>') + sum eq_length (fset \<E> \<inter> fset \<E>') =
      sum eq_length (fset \<E>) + sum eq_length (fset \<E>')"
    by (rule sum.union_inter) simp_all
  then show ?thesis
    by (simp add: eqs_length_def)
qed

lemma eqs_length_singleton [simp]: "eqs_length {|e|} = eq_length e"
  by (simp add: eqs_length_def)

lemma eqs_length_finsert_le: "eqs_length (finsert e \<E>) \<le> eq_length e + eqs_length \<E>"
  by (cases "e |\<in>| \<E>") (simp_all add: eqs_length_finsert finsert_absorb)

text \<open>Replacing an equation by equations of smaller total length decreases the length.  The
  displayed equation is not in the rest of the set (note E3).\<close>

lemma eqs_length_replace:
  assumes "e |\<notin>| \<E>" and "eqs_length N < eq_length e"
  shows "eqs_length (\<E> |\<union>| N) < eqs_length (finsert e \<E>)"
proof -
  have "eqs_length (\<E> |\<union>| N) \<le> eqs_length \<E> + eqs_length N"
    by (rule eqs_length_funion_le)
  also have "\<dots> < eqs_length \<E> + eq_length e"
    using assms(2) by simp
  also have "\<dots> = eqs_length (finsert e \<E>)"
    using assms(1) by (simp add: eqs_length_finsert add.commute)
  finally show ?thesis .
qed

lemma length_funfun: "(a::nat) * c + b * d < (a + b + 1) * (c + d + 1)"
  by (simp add: algebra_simps)

lemma length_etype1: "(a::nat) * b < (a + 2) * (b + 2)"
  by (simp add: algebra_simps)

lemma eqs_length_pair_eqs:
  "eqs_length (pair_eqs m m') \<le>
    (\<Sum>x \<in> fset (fmdom m). the (fmlookup (fmmap ty_length m) x)) *
    (\<Sum>x \<in> fset (fmdom m'). the (fmlookup (fmmap ty_length m') x))"
proof -
  let ?f = "\<lambda>x. Upair (the (fmlookup m x)) (the (fmlookup m' x))"
  let ?a = "\<lambda>x. the (fmlookup (fmmap ty_length m) x)" and ?b = "\<lambda>x. the (fmlookup (fmmap ty_length m') x)"
  let ?D = "fset (fmdom m) \<inter> fset (fmdom m')"
  have "eqs_length (pair_eqs m m') = sum eq_length (?f ` ?D)"
    by (simp add: eqs_length_def pair_eqs_def)
  also have "\<dots> \<le> sum (eq_length \<circ> ?f) ?D"
    by (rule sum_image_le) simp_all
  also have "\<dots> = (\<Sum>x \<in> ?D. ?a x * ?b x)"
    by (rule sum.cong) (auto simp: fmlookup_dom_iff)
  also have "\<dots> \<le> (\<Sum>x \<in> ?D. ?a x * (\<Sum>y \<in> fset (fmdom m'). ?b y))"
  proof (rule sum_mono)
    fix x
    assume x: "x \<in> ?D"
    have "?b x \<le> (\<Sum>y \<in> fset (fmdom m'). ?b y)"
      using x by (intro member_le_sum) simp_all
    then show "?a x * ?b x \<le> ?a x * (\<Sum>y \<in> fset (fmdom m'). ?b y)"
      by (rule mult_left_mono) simp
  qed
  also have "\<dots> = (\<Sum>x \<in> ?D. ?a x) * (\<Sum>y \<in> fset (fmdom m'). ?b y)"
    by (simp add: sum_distrib_right)
  also have "\<dots> \<le> (\<Sum>x \<in> fset (fmdom m). ?a x) * (\<Sum>y \<in> fset (fmdom m'). ?b y)"
    by (intro mult_right_mono sum_mono2) auto
  finally show ?thesis .
qed

subsection \<open>Lemma 5.18: termination of the transformation\<close>

text \<open>\<open>unsolved \<E>\<close> is \<open>u(\<E>)\<close>: the number of variables occurring in \<open>\<E>\<close> that are not solved
  variables of \<open>\<E>\<close> (note E8).\<close>

definition unsolved :: "teqs \<Rightarrow> nat" where
  "unsolved \<E> = card (eqs_vars \<E> - solved_vars \<E>)"

lemma not_solved_var:
  assumes "\<not> eq_solved \<E> e" and "e |\<in>| \<E>" and "v \<in> eq_vars e"
  shows "v \<notin> solved_vars \<E>"
proof
  assume "v \<in> solved_vars \<E>"
  then obtain T where s: "solved_in \<E> v T"
    by (auto simp: solved_vars_def)
  then have "e = Upair (var_ty v) T"
    using assms(2,3) by (rule solved_in_occurs)
  then show False
    using assms(1) s by (auto simp: eq_solved_def)
qed

lemma not_eq_solved_same: "\<not> eq_solved \<E> (Upair A A)"
  by (auto simp: eq_solved_def solved_in_def)

lemma var_ty_neq_TFun [simp]: "var_ty v \<noteq> A \<rightarrow> B" "A \<rightarrow> B \<noteq> var_ty v"
  by (cases v; simp)+

lemma not_eq_solved_fun: "\<not> eq_solved \<E> (Upair (A \<rightarrow> B) (C \<rightarrow> D))"
  by (auto simp: eq_solved_def)

lemma not_eq_solved_etype1:
  assumes "fmdom m = fmdom m'"
  shows "\<not> eq_solved \<E> (Upair (TEnv (Env m \<rho>)) (TEnv (Env m' \<rho>)))"
proof
  assume "eq_solved \<E> (Upair (TEnv (Env m \<rho>)) (TEnv (Env m' \<rho>)))"
  then obtain v T where e: "Upair (TEnv (Env m \<rho>)) (TEnv (Env m' \<rho>)) = Upair (var_ty v) T"
    and s: "solved_in \<E> v T"
    by (auto simp: eq_solved_def)
  have "T = var_ty v"
  proof (cases "var_ty v = TEnv (Env m \<rho>)")
    case True
    then have "m = fmempty"
      by (cases v) auto
    then have "m' = fmempty"
      using assms by (metis fmdom_empty fmrestrict_fset_dom fmrestrict_fset_null)
    then show ?thesis
      using e True \<open>m = fmempty\<close> by auto
  next
    case False
    then have v: "var_ty v = TEnv (Env m' \<rho>)" and T: "T = TEnv (Env m \<rho>)"
      using e by auto
    then have "m' = fmempty"
      by (cases v) auto
    then have "m = fmempty"
      using assms by (metis fmdom_empty fmrestrict_fset_dom fmrestrict_fset_null)
    then show ?thesis
      using v T \<open>m' = fmempty\<close> by auto
  qed
  then show False
    using s by (auto simp: solved_in_def)
qed

text \<open>No transformation step turns a solved variable into an unsolved one (note E8).
  The step replaces the displayed equation \<open>e\<close>, which is not solved, applies a valid
  substitution \<open>\<sigma>\<close> with \<open>dom(\<sigma>)\<close> among the variables of \<open>e\<close> to the rest, and adds equations
  whose variables are variables of \<open>e\<close> or fresh variables in \<open>X\<close>.\<close>

lemma solved_vars_step:
  assumes "e |\<notin>| \<E>" and "\<not> eq_solved (finsert e \<E>) e" and "valid_subst \<sigma>"
    and img: "\<And>w. w \<in> eqs_vars (finsert e \<E>) \<Longrightarrow> ftv (vimg \<sigma> w) \<subseteq> insert w (eq_vars e \<union> X)"
    and dom: "sdom \<sigma> \<subseteq> eq_vars e"
    and sub1: "eqs_subst \<sigma> \<E> |\<subseteq>| \<E>'" and sub2: "\<E>' |\<subseteq>| eqs_subst \<sigma> \<E> |\<union>| N"
    and N: "eqs_vars N \<subseteq> eq_vars e \<union> X" and X: "X \<inter> eqs_vars (finsert e \<E>) = {}"
  shows "solved_vars (finsert e \<E>) \<subseteq> solved_vars \<E>'"
proof
  fix v
  assume "v \<in> solved_vars (finsert e \<E>)"
  then obtain T where s: "solved_in (finsert e \<E>) v T"
    by (auto simp: solved_vars_def)
  let ?ev = "Upair (var_ty v) T"
  have ev: "?ev |\<in>| finsert e \<E>" and vT: "v \<notin> ftv T"
    and occ: "v \<notin> eqs_vars (finsert e \<E> |-| {|?ev|})" and vv: "valid_vsubst v T"
    using s by (simp_all add: solved_in_def)
  have ne: "?ev \<noteq> e"
    using s assms(2) by (auto simp: eq_solved_def)
  then have ev': "?ev |\<in>| \<E>"
    using ev by simp
  have "v \<in> eqs_vars (finsert e \<E>)"
    using ev by (auto intro: eqs_varsI)
  then have vX: "v \<notin> X"
    using X by blast
  have ve: "v \<notin> eq_vars e"
  proof
    assume "v \<in> eq_vars e"
    then have "e = ?ev"
      using solved_in_occurs[OF s] by simp
    with ne show False
      by simp
  qed
  have v\<sigma>: "vimg \<sigma> v = var_ty v"
    using dom ve by (auto simp: in_sdom_vimg)
  have avoid: "v \<notin> ftv (vimg \<sigma> w)" if "w \<in> eqs_vars (finsert e \<E>)" and "w \<noteq> v" for w
    using img[OF that(1)] that(2) ve vX by blast
  have T': "Upair (var_ty v) (tsubst \<sigma> T) |\<in>| \<E>'"
  proof -
    have "eq_subst \<sigma> ?ev |\<in>| eqs_subst \<sigma> \<E>"
      unfolding eqs_subst_def by (rule fimageI[OF ev'])
    moreover have "eq_subst \<sigma> ?ev = Upair (var_ty v) (tsubst \<sigma> T)"
      using v\<sigma> by simp
    ultimately show ?thesis
      using sub1 by (metis fsubsetD)
  qed
  have "v \<notin> ftv (tsubst \<sigma> T)"
  proof
    assume "v \<in> ftv (tsubst \<sigma> T)"
    then obtain w where w: "w \<in> ftv T" "v \<in> ftv (vimg \<sigma> w)"
      using ftv_tsubst by blast
    have "w \<in> eqs_vars (finsert e \<E>)"
      using w(1) ev by (auto intro: eqs_varsI)
    moreover have "w \<noteq> v"
      using w(1) vT by auto
    ultimately show False
      using avoid w(2) by blast
  qed
  moreover have "v \<notin> eqs_vars (\<E>' |-| {|Upair (var_ty v) (tsubst \<sigma> T)|})"
  proof
    assume "v \<in> eqs_vars (\<E>' |-| {|Upair (var_ty v) (tsubst \<sigma> T)|})"
    then obtain e'' where e'': "e'' |\<in>| \<E>'" "e'' \<noteq> Upair (var_ty v) (tsubst \<sigma> T)" "v \<in> eq_vars e''"
      by (auto elim: eqs_varsE)
    from e''(1) sub2 have "e'' |\<in>| eqs_subst \<sigma> \<E> \<or> e'' |\<in>| N"
      by auto
    then show False
    proof
      assume "e'' |\<in>| N"
      then have "v \<in> eqs_vars N"
        using e''(3) by (rule eqs_varsI)
      then show False
        using N ve vX by blast
    next
      assume "e'' |\<in>| eqs_subst \<sigma> \<E>"
      then obtain e' where e': "e' |\<in>| \<E>" "e'' = eq_subst \<sigma> e'"
        by (auto simp: fmember_eqs_subst)
      have "e' \<noteq> ?ev"
        using e' e''(2) v\<sigma> by auto
      then have "e' |\<in>| finsert e \<E> |-| {|?ev|}"
        using e'(1) by simp
      then have ve': "v \<notin> eq_vars e'"
        using occ by (auto intro: eqs_varsI)
      obtain w where w: "w \<in> eq_vars e'" "v \<in> ftv (vimg \<sigma> w)"
        using eq_vars_eq_subst[of \<sigma> e'] e''(3) e'(2) by blast
      have "w \<in> eqs_vars (finsert e \<E>)"
        using w(1) e'(1) by (auto intro: eqs_varsI)
      moreover have "w \<noteq> v"
        using w(1) ve' by auto
      ultimately show False
        using avoid w(2) by blast
    qed
  qed
  moreover have "valid_vsubst v (tsubst \<sigma> T)"
  proof (cases v)
    case (Inl \<alpha>)
    then show ?thesis
      using vv valid_tsubst[OF assms(3)] by simp
  next
    case (Inr \<rho>)
    then obtain E where TE: "T = TEnv E" and vE: "valid_subst (esingle \<rho> E)"
      using vv by (auto simp: valid_vsubst_Inr)
    have "valid_subst (esingle \<rho> E \<circ>\<^sub>s \<sigma>)"
      using vE assms(3) by (rule valid_scomp)
    then have "valid_env (esubst \<sigma> E) \<and> edom (esubst \<sigma> E) |\<inter>| pvar \<rho> = {||} \<and>
        pvar \<rho> |\<subseteq>| pvar (erow (esubst \<sigma> E))"
      using valid_substD(2-4)[of "esingle \<rho> E \<circ>\<^sub>s \<sigma>" \<rho>] by (simp add: scomp_def)
    then show ?thesis
      using Inr TE by (simp add: valid_esingle_iff)
  qed
  ultimately have "solved_in \<E>' v (tsubst \<sigma> T)"
    using T' by (simp add: solved_in_def)
  then show "v \<in> solved_vars \<E>'"
    by (auto simp: solved_vars_def)
qed

lemma unsolved_le:
  assumes "eqs_vars \<E>' \<subseteq> eqs_vars \<E> \<union> X" and "solved_vars \<E> \<union> Y \<subseteq> solved_vars \<E>'"
    and "Y \<subseteq> eqs_vars \<E> - solved_vars \<E>" and "finite X"
  shows "unsolved \<E>' + card Y \<le> unsolved \<E> + card X"
proof -
  let ?A = "eqs_vars \<E> - solved_vars \<E>"
  have fin: "finite ?A"
    by simp
  have finY: "finite Y"
    using assms(3) fin by (rule finite_subset)
  have "eqs_vars \<E>' - solved_vars \<E>' \<subseteq> (?A - Y) \<union> X"
    using assms(1,2) by blast
  then have "unsolved \<E>' \<le> card ((?A - Y) \<union> X)"
    unfolding unsolved_def using fin assms(4) by (intro card_mono) simp_all
  also have "\<dots> \<le> card (?A - Y) + card X"
    by (rule card_Un_le)
  also have "card (?A - Y) = card ?A - card Y"
    using finY assms(3) by (rule card_Diff_subset)
  finally have "unsolved \<E>' \<le> card ?A - card Y + card X" .
  moreover have "card Y \<le> card ?A"
    using fin assms(3) by (rule card_mono)
  ultimately show ?thesis
    unfolding unsolved_def by linarith
qed

text \<open>The substitution of Tr Etype Etype2 removes \<open>\<rho>\<close> and \<open>\<rho>'\<close> (note E6).\<close>

lemma etype2_rho_not_in:
  assumes "etype2_cond m \<rho> m' \<rho>'" and "\<rho> \<noteq> \<rho>'" and "\<rho>'' \<noteq> \<rho>" and "\<rho>'' \<noteq> \<rho>'"
  shows "Inr \<rho> \<notin> ftv (vimg (etype2_subst m \<rho> m' \<rho>' \<rho>'') (Inr \<rho>))"
    and "Inr \<rho>' \<notin> ftv (vimg (etype2_subst m \<rho> m' \<rho>' \<rho>'') (Inr \<rho>))"
proof -
  let ?\<sigma>1 = "esingle \<rho>' (Env (bdiff m m') \<rho>'')"
  have C: "Inr \<rho> \<notin> ftv C" if "fmlookup (bdiff m' m) z = Some C" for z C
    using assms(1) that by (auto simp: etype2_cond_def)
  have B: "Inr \<rho>' \<notin> ftv B" if "fmlookup (bdiff m m') y = Some B" for y B
    using assms(1) that by (auto simp: etype2_cond_def)
  have BC: "Inr \<rho> \<notin> ftv B" if "fmlookup (bdiff m m') y = Some B" and "fmlookup (bdiff m' m) z = Some C"
    and "Inr \<rho>' \<in> ftv C" for y B z C
    using assms(1) that by (auto simp: etype2_cond_def)
  have main: "Inr \<sigma> \<notin> ftv (tsubst ?\<sigma>1 C)" if z: "fmlookup (bdiff m' m) z = Some C"
    and \<sigma>: "\<sigma> = \<rho> \<or> \<sigma> = \<rho>'" for z C \<sigma>
  proof
    assume "Inr \<sigma> \<in> ftv (tsubst ?\<sigma>1 C)"
    then obtain u where u: "u \<in> ftv C" "Inr \<sigma> \<in> ftv (vimg ?\<sigma>1 u)"
      using ftv_tsubst by blast
    show False
    proof (cases "u = Inr \<rho>'")
      case True
      then have "Inr \<sigma> \<in> ftv_env (Env (bdiff m m') \<rho>'')"
        using u(2) by (simp add: vimg_esingle del: ftv_env.simps)
      then obtain y B where y: "fmlookup (bdiff m m') y = Some B" and "Inr \<sigma> \<in> ftv B"
        using \<sigma> assms(3,4) unfolding ftv_env_iff by auto
      then show False
        using \<sigma> B BC[OF y z] u(1) True by auto
    next
      case False
      then have "u = Inr \<sigma>"
        using u(2) by (simp add: vimg_esingle)
      then show False
        using \<sigma> u(1) C[OF z] False by auto
    qed
  qed
  have "snd (etype2_subst m \<rho> m' \<rho>' \<rho>'') \<rho> = Env (fmmap (tsubst ?\<sigma>1) (bdiff m' m)) \<rho>''"
    using assms(2) by (simp add: etype2_subst_apply)
  moreover have "Inr \<sigma> \<notin> ftv_env (Env (fmmap (tsubst ?\<sigma>1) (bdiff m' m)) \<rho>'')"
    if \<sigma>: "\<sigma> = \<rho> \<or> \<sigma> = \<rho>'" for \<sigma>
  proof
    assume "Inr \<sigma> \<in> ftv_env (Env (fmmap (tsubst ?\<sigma>1) (bdiff m' m)) \<rho>'')"
    moreover have "Inr \<sigma> \<noteq> Inr \<rho>''"
      using \<sigma> assms(3,4) by auto
    ultimately obtain z A where "fmlookup (fmmap (tsubst ?\<sigma>1) (bdiff m' m)) z = Some A" and "Inr \<sigma> \<in> ftv A"
      unfolding ftv_env_iff by blast
    then show False
      using main \<sigma> by auto
  qed
  ultimately show "Inr \<rho> \<notin> ftv (vimg (etype2_subst m \<rho> m' \<rho>' \<rho>'') (Inr \<rho>))"
    and "Inr \<rho>' \<notin> ftv (vimg (etype2_subst m \<rho> m' \<rho>' \<rho>'') (Inr \<rho>))"
    by (simp_all del: ftv_env.simps)
qed

lemma etype2_elim:
  assumes "etype2_cond m \<rho> m' \<rho>'" and "\<rho> \<noteq> \<rho>'" and "\<rho>'' \<noteq> \<rho>" and "\<rho>'' \<noteq> \<rho>'"
    and "\<sigma> = \<rho> \<or> \<sigma> = \<rho>'"
  shows "Inr \<sigma> \<notin> ftv (vimg (etype2_subst m \<rho> m' \<rho>' \<rho>'') w)"
proof -
  have \<rho>: "Inr \<sigma> \<notin> ftv (vimg (etype2_subst m \<rho> m' \<rho>' \<rho>'') (Inr \<rho>))"
    using etype2_rho_not_in[OF assms(1-4)] assms(5) by blast
  have "Inr \<sigma> \<notin> ftv (vimg (etype2_subst m' \<rho>' m \<rho> \<rho>'') (Inr \<rho>'))"
    using etype2_rho_not_in[of m' \<rho>' m \<rho> \<rho>''] assms by (auto simp: etype2_cond_sym)
  then have \<rho>': "Inr \<sigma> \<notin> ftv (vimg (etype2_subst m \<rho> m' \<rho>' \<rho>'') (Inr \<rho>'))"
    using assms(2) by (simp add: etype2_subst_sym)
  show ?thesis
  proof (cases "w = Inr \<rho> \<or> w = Inr \<rho>'")
    case True
    then show ?thesis
      using \<rho> \<rho>' by blast
  next
    case False
    then have "vimg (etype2_subst m \<rho> m' \<rho>' \<rho>'') w = var_ty w"
      using assms(2) by (simp add: vimg_etype2_subst)
    then show ?thesis
      using False assms(5) by auto
  qed
qed

lemma etype2_elim_tsubst:
  assumes "etype2_cond m \<rho> m' \<rho>'" and "\<rho> \<noteq> \<rho>'" and "\<rho>'' \<noteq> \<rho>" and "\<rho>'' \<noteq> \<rho>'"
    and "\<sigma> = \<rho> \<or> \<sigma> = \<rho>'"
  shows "Inr \<sigma> \<notin> ftv (tsubst (etype2_subst m \<rho> m' \<rho>' \<rho>'') A)"
  using ftv_tsubst[of "etype2_subst m \<rho> m' \<rho>' \<rho>''" A] etype2_elim[OF assms] by blast

lemma eqs_vars_etype2_eqs:
  assumes "etype2_cond m \<rho> m' \<rho>'" and "\<rho> \<noteq> \<rho>'"
  shows "eqs_vars (etype2_eqs m \<rho> m' \<rho>' \<rho>'') \<subseteq>
    insert (Inr \<rho>'') (ftv_env (Env m \<rho>) \<union> ftv_env (Env m' \<rho>'))"
proof -
  let ?\<theta> = "etype2_subst m \<rho> m' \<rho>' \<rho>''"
  let ?X = "insert (Inr \<rho>'') (ftv_env (Env m \<rho>) \<union> ftv_env (Env m' \<rho>'))"
  have LR: "Inr \<rho> \<in> ftv_env (Env m \<rho>)" "Inr \<rho>' \<in> ftv_env (Env m' \<rho>')"
    by simp_all
  have img: "ftv (vimg ?\<theta> w) \<subseteq> insert w ?X" for w
    using ftv_vimg_etype2_subst[OF assms(2)] by blast
  have "eqs_vars (eqs_subst ?\<theta> (pair_eqs m m')) \<subseteq> ?X"
    using eqs_vars_pair_eqs[of m m' \<rho> \<rho>'] img by (intro eqs_vars_eqs_subst_subset) blast
  moreover have "ftv (vimg ?\<theta> (Inr \<rho>)) \<subseteq> ?X" and "ftv (vimg ?\<theta> (Inr \<rho>')) \<subseteq> ?X"
    using img[of "Inr \<rho>"] img[of "Inr \<rho>'"] LR by blast+
  ultimately show ?thesis
    using LR by (simp add: etype2_eqs_vimg[OF assms] del: ftv_env.simps vimg_simps)
qed

lemma utr_decreases:
  assumes "S \<Rrightarrow>\<^sub>u S'" and "uinv S"
  shows "unsolved (fst S') < unsolved (fst S) \<or>
    (unsolved (fst S') \<le> unsolved (fst S) \<and> eqs_length (fst S') < eqs_length (fst S))"
  using assms(1)
proof cases
  case (TvarTvar e \<alpha> \<E> V)
  have "solved_vars (finsert e \<E>) \<subseteq> solved_vars \<E>"
    using TvarTvar not_eq_solved_same
    by (intro solved_vars_step[where \<sigma> = id_subst and N = "{||}" and X = "{}"])
      (simp_all add: eqs_subst_idle)
  then have "unsolved \<E> + card ({} :: (tvar + evar) set) \<le> unsolved (finsert e \<E>) + card ({} :: (tvar + evar) set)"
    by (intro unsolved_le) auto
  moreover have "eqs_length \<E> < eqs_length (finsert e \<E>)"
    using TvarTvar eq_length_pos[of e] by (simp add: eqs_length_finsert)
  ultimately show ?thesis
    using TvarTvar by simp
next
  case (TvarType e \<alpha> A \<E> V)
  let ?\<sigma> = "tsingle \<alpha> A"
  have vA: "valid_ty A" and eA: "eq_vars e = insert (Inl \<alpha>) (ftv A)"
    using assms(2) TvarType by auto
  have v\<sigma>: "valid_subst ?\<sigma>"
    using vA by (simp add: valid_tsingle_iff)
  have img: "ftv (vimg ?\<sigma> w) \<subseteq> insert w (eq_vars e)" for w
    using eA by (auto simp: vimg_tsingle)
  have sv: "solved_vars (finsert e \<E>) \<subseteq> solved_vars (finsert e (eqs_subst ?\<sigma> \<E>))"
    using TvarType v\<sigma> img sdom_tsingle[of \<alpha> A] eA
    by (intro solved_vars_step[where N = "{|e|}" and X = "{}"]) auto
  have new: "Inl \<alpha> \<in> solved_vars (finsert e (eqs_subst ?\<sigma> \<E>))"
  proof -
    have "Inl \<alpha> \<notin> eqs_vars (eqs_subst ?\<sigma> \<E>)"
    proof
      assume "Inl \<alpha> \<in> eqs_vars (eqs_subst ?\<sigma> \<E>)"
      then obtain w where "Inl \<alpha> \<in> ftv (vimg ?\<sigma> w)"
        using eqs_vars_eqs_subst by blast
      then show False
        using TvarType by (auto simp: vimg_tsingle split: if_splits)
    qed
    then have "Inl \<alpha> \<notin> eqs_vars (finsert e (eqs_subst ?\<sigma> \<E>) |-| {|e|})"
      using eqs_vars_mono[of "finsert e (eqs_subst ?\<sigma> \<E>) |-| {|e|}" "eqs_subst ?\<sigma> \<E>"] by auto
    then have "solved_in (finsert e (eqs_subst ?\<sigma> \<E>)) (Inl \<alpha>) A"
      using TvarType vA by (simp add: solved_in_def)
    then show ?thesis
      by (auto simp: solved_vars_def)
  qed
  have old: "Inl \<alpha> \<notin> solved_vars (finsert e \<E>)"
    using TvarType by (intro not_solved_var) auto
  have "eqs_vars (finsert e (eqs_subst ?\<sigma> \<E>)) \<subseteq> eqs_vars (finsert e \<E>) \<union> {}"
    using img eqs_vars_eqs_subst_subset[of \<E> ?\<sigma> "eqs_vars (finsert e \<E>)"] by auto
  then have "unsolved (finsert e (eqs_subst ?\<sigma> \<E>)) + card {Inl \<alpha> :: tvar + evar} \<le> unsolved (finsert e \<E>) + card ({} :: (tvar + evar) set)"
    using sv new old TvarType by (intro unsolved_le) auto
  then show ?thesis
    using TvarType by simp
next
  case (FunFun e A B C D \<E> V)
  have "solved_vars (finsert e \<E>) \<subseteq> solved_vars (\<E> |\<union>| {|Upair A C, Upair B D|})"
    using FunFun not_eq_solved_fun
    by (intro solved_vars_step[where \<sigma> = id_subst and N = "{|Upair A C, Upair B D|}" and X = "{}"])
      (auto simp: eqs_subst_idle)
  then have "unsolved (\<E> |\<union>| {|Upair A C, Upair B D|}) + card ({} :: (tvar + evar) set) \<le> unsolved (finsert e \<E>) + card ({} :: (tvar + evar) set)"
    using FunFun by (intro unsolved_le) auto
  moreover have "eqs_length (\<E> |\<union>| {|Upair A C, Upair B D|}) < eqs_length (finsert e \<E>)"
  proof (rule eqs_length_replace)
    show "e |\<notin>| \<E>"
      using FunFun by simp
    have "eqs_length {|Upair A C, Upair B D|} \<le> eq_length (Upair A C) + eq_length (Upair B D)"
      using eqs_length_finsert_le[of "Upair A C" "{|Upair B D|}"] by (simp only: eqs_length_singleton)
    also have "\<dots> < eq_length e"
      using \<open>e = Upair (A \<rightarrow> B) (C \<rightarrow> D)\<close> length_funfun by simp
    finally show "eqs_length {|Upair A C, Upair B D|} < eq_length e" .
  qed
  ultimately show ?thesis
    using FunFun by simp
next
  case (EvarEvar e \<rho> \<E> V)
  have "solved_vars (finsert e \<E>) \<subseteq> solved_vars \<E>"
    using EvarEvar not_eq_solved_same
    by (intro solved_vars_step[where \<sigma> = id_subst and N = "{||}" and X = "{}"])
      (simp_all add: eqs_subst_idle)
  then have "unsolved \<E> + card ({} :: (tvar + evar) set) \<le> unsolved (finsert e \<E>) + card ({} :: (tvar + evar) set)"
    by (intro unsolved_le) auto
  moreover have "eqs_length \<E> < eqs_length (finsert e \<E>)"
    using EvarEvar eq_length_pos[of e] by (simp add: eqs_length_finsert)
  ultimately show ?thesis
    using EvarEvar by simp
next
  case (EvarEtype e \<rho> E \<E> V)
  let ?\<sigma> = "esingle \<rho> E"
  have eE: "eq_vars e = insert (Inr \<rho>) (ftv_env E)"
    using EvarEtype by (simp del: ftv_env.simps)
  have img: "ftv (vimg ?\<sigma> w) \<subseteq> insert w (eq_vars e)" for w
    using eE by (auto simp: vimg_esingle simp del: ftv_env.simps)
  have sv: "solved_vars (finsert e \<E>) \<subseteq> solved_vars (finsert e (eqs_subst ?\<sigma> \<E>))"
    using EvarEtype img sdom_esingle[of \<rho> E] eE
    by (intro solved_vars_step[where N = "{|e|}" and X = "{}"]) auto
  have new: "Inr \<rho> \<in> solved_vars (finsert e (eqs_subst ?\<sigma> \<E>))"
  proof -
    have "Inr \<rho> \<notin> eqs_vars (eqs_subst ?\<sigma> \<E>)"
    proof
      assume "Inr \<rho> \<in> eqs_vars (eqs_subst ?\<sigma> \<E>)"
      then obtain w where "Inr \<rho> \<in> ftv (vimg ?\<sigma> w)"
        using eqs_vars_eqs_subst by blast
      then show False
        using EvarEtype by (auto simp: vimg_esingle split: if_splits simp del: ftv_env.simps)
    qed
    then have "Inr \<rho> \<notin> eqs_vars (finsert e (eqs_subst ?\<sigma> \<E>) |-| {|e|})"
      using eqs_vars_mono[of "finsert e (eqs_subst ?\<sigma> \<E>) |-| {|e|}" "eqs_subst ?\<sigma> \<E>"] by auto
    then have "solved_in (finsert e (eqs_subst ?\<sigma> \<E>)) (Inr \<rho>) (TEnv E)"
      using EvarEtype by (simp add: solved_in_def del: ftv_env.simps)
    then show ?thesis
      by (auto simp: solved_vars_def)
  qed
  have old: "Inr \<rho> \<notin> solved_vars (finsert e \<E>)"
    using EvarEtype by (intro not_solved_var) auto
  have "eqs_vars (finsert e (eqs_subst ?\<sigma> \<E>)) \<subseteq> eqs_vars (finsert e \<E>) \<union> {}"
    using img eqs_vars_eqs_subst_subset[of \<E> ?\<sigma> "eqs_vars (finsert e \<E>)"] by auto
  then have "unsolved (finsert e (eqs_subst ?\<sigma> \<E>)) + card {Inr \<rho> :: tvar + evar} \<le> unsolved (finsert e \<E>) + card ({} :: (tvar + evar) set)"
    using sv new old EvarEtype by (intro unsolved_le) auto
  then show ?thesis
    using EvarEtype by simp
next
  case (EtypeEtype1 e m \<rho> m' \<E> V)
  have eP: "eqs_vars (pair_eqs m m') \<subseteq> eq_vars e"
    using eqs_vars_pair_eqs[of m m' \<rho> \<rho>] EtypeEtype1 by (simp del: ftv_env.simps)
  have "solved_vars (finsert e \<E>) \<subseteq> solved_vars (\<E> |\<union>| pair_eqs m m')"
    using EtypeEtype1 not_eq_solved_etype1 eP
    by (intro solved_vars_step[where \<sigma> = id_subst and N = "pair_eqs m m'" and X = "{}"])
      (auto simp: eqs_subst_idle)
  then have "unsolved (\<E> |\<union>| pair_eqs m m') + card ({} :: (tvar + evar) set) \<le> unsolved (finsert e \<E>) + card ({} :: (tvar + evar) set)"
    using eP EtypeEtype1 by (intro unsolved_le) auto
  moreover have "eqs_length (\<E> |\<union>| pair_eqs m m') < eqs_length (finsert e \<E>)"
  proof -
    let ?a = "\<Sum>x \<in> fset (fmdom m). the (fmlookup (fmmap ty_length m) x)"
    let ?b = "\<Sum>x \<in> fset (fmdom m'). the (fmlookup (fmmap ty_length m') x)"
    have "eqs_length (pair_eqs m m') \<le> ?a * ?b"
      by (rule eqs_length_pair_eqs)
    also have "\<dots> < (?a + 2) * (?b + 2)"
      by (rule length_etype1)
    also have "\<dots> = eq_length e"
      using EtypeEtype1 by simp
    finally have "eqs_length (pair_eqs m m') < eq_length e" .
    then show ?thesis
      using EtypeEtype1 by (intro eqs_length_replace) simp_all
  qed
  ultimately show ?thesis
    using EtypeEtype1 by simp
next
  case (EtypeEtype2 e m \<rho> m' \<rho>' \<E> \<rho>'' V)
  let ?\<theta> = "etype2_subst m \<rho> m' \<rho>' \<rho>''"
  let ?\<E>' = "eqs_subst ?\<theta> \<E> |\<union>| etype2_eqs m \<rho> m' \<rho>' \<rho>''"
  have vL: "valid_env (Env m \<rho>)" and vR: "valid_env (Env m' \<rho>')"
    using assms(2) EtypeEtype2 by auto
  have eV: "eqs_vars (finsert e \<E>) \<subseteq> fset V"
    using assms(2) EtypeEtype2 by simp
  have eLR: "eq_vars e = ftv_env (Env m \<rho>) \<union> ftv_env (Env m' \<rho>')"
    using EtypeEtype2 by (simp del: ftv_env.simps)
  have \<rho>e: "Inr \<rho> \<in> eq_vars e" "Inr \<rho>' \<in> eq_vars e"
    using eLR by simp_all
  have \<rho>''V: "Inr \<rho>'' \<notin> eqs_vars (finsert e \<E>)"
    using eV EtypeEtype2 by auto
  have \<rho>''\<rho>: "\<rho>'' \<noteq> \<rho>" "\<rho>'' \<noteq> \<rho>'"
    using \<rho>''V \<rho>e by (auto simp: eqs_vars_def)
  have v\<theta>: "valid_subst ?\<theta>"
    using vL vR EtypeEtype2 by (intro valid_etype2_subst) simp_all
  have cond: "etype2_cond m \<rho> m' \<rho>'" and neq: "\<rho> \<noteq> \<rho>'"
    using EtypeEtype2 by simp_all
  have img: "ftv (vimg ?\<theta> w) \<subseteq> insert w (eq_vars e \<union> {Inr \<rho>''})" for w
    using ftv_vimg_etype2_subst[OF neq, of m m' \<rho>'' w] eLR by blast
  have N: "eqs_vars (etype2_eqs m \<rho> m' \<rho>' \<rho>'') \<subseteq> eq_vars e \<union> {Inr \<rho>''}"
    using eqs_vars_etype2_eqs[OF cond neq, of \<rho>''] eLR by blast
  have sv: "solved_vars (finsert e \<E>) \<subseteq> solved_vars ?\<E>'"
    using EtypeEtype2 v\<theta> img sdom_etype2_subst[of m \<rho> m' \<rho>' \<rho>''] \<rho>e N \<rho>''V
    by (intro solved_vars_step[where N = "etype2_eqs m \<rho> m' \<rho>' \<rho>''" and X = "{Inr \<rho>''}"]) auto
  have new: "Inr \<sigma> \<in> solved_vars ?\<E>'" if \<sigma>: "\<sigma> = \<rho> \<or> \<sigma> = \<rho>'" for \<sigma>
  proof -
    have elim: "Inr \<sigma> \<notin> ftv (tsubst ?\<theta> A)" for A
      using etype2_elim_tsubst[OF cond neq \<rho>''\<rho> \<sigma>] .
    have elim_eqs: "Inr \<sigma> \<notin> eqs_vars (eqs_subst ?\<theta> \<E>')" for \<E>'
    proof
      assume "Inr \<sigma> \<in> eqs_vars (eqs_subst ?\<theta> \<E>')"
      then obtain e' where "e' |\<in>| \<E>'" and "Inr \<sigma> \<in> eq_vars (eq_subst ?\<theta> e')"
        by (auto simp: eqs_vars_def fmember_eqs_subst)
      then show False
        using elim by (cases e') auto
    qed
    let ?e\<sigma> = "Upair (var_ty (Inr \<sigma>)) (vimg ?\<theta> (Inr \<sigma>))"
    let ?\<sigma>' = "if \<sigma> = \<rho> then \<rho>' else \<rho>"
    have other: "?\<sigma>' \<noteq> \<sigma>" "?\<sigma>' = \<rho> \<or> ?\<sigma>' = \<rho>'"
      using \<sigma> neq by auto
    have E': "?\<E>' = eqs_subst ?\<theta> \<E> |\<union>| eqs_subst ?\<theta> (pair_eqs m m') |\<union>|
        {|?e\<sigma>, Upair (var_ty (Inr ?\<sigma>')) (vimg ?\<theta> (Inr ?\<sigma>'))|}"
      using \<sigma> etype2_eqs_vimg[OF cond neq, of \<rho>''] by auto
    have "Inr \<sigma> \<notin> ftv (vimg ?\<theta> (Inr \<sigma>))"
      using etype2_elim[OF cond neq \<rho>''\<rho> \<sigma>] .
    moreover have "Inr \<sigma> \<notin> ftv (vimg ?\<theta> (Inr ?\<sigma>'))"
      using etype2_elim[OF cond neq \<rho>''\<rho> \<sigma>] .
    moreover have "Inr \<sigma> \<notin> eqs_vars (?\<E>' |-| {|?e\<sigma>|})"
    proof
      assume "Inr \<sigma> \<in> eqs_vars (?\<E>' |-| {|?e\<sigma>|})"
      then obtain e' where e': "e' |\<in>| ?\<E>'" "e' \<noteq> ?e\<sigma>" "Inr \<sigma> \<in> eq_vars e'"
        by (auto elim: eqs_varsE)
      from e'(1,2) have "e' |\<in>| eqs_subst ?\<theta> \<E> \<or> e' |\<in>| eqs_subst ?\<theta> (pair_eqs m m') \<or>
          e' = Upair (var_ty (Inr ?\<sigma>')) (vimg ?\<theta> (Inr ?\<sigma>'))"
        unfolding E' by blast
      then show False
      proof (elim disjE)
        assume "e' |\<in>| eqs_subst ?\<theta> \<E>"
        then show False
          using e'(3) elim_eqs[of \<E>] by (auto intro: eqs_varsI)
      next
        assume "e' |\<in>| eqs_subst ?\<theta> (pair_eqs m m')"
        then show False
          using e'(3) elim_eqs[of "pair_eqs m m'"] by (auto intro: eqs_varsI)
      next
        assume "e' = Upair (var_ty (Inr ?\<sigma>')) (vimg ?\<theta> (Inr ?\<sigma>'))"
        then have "Inr \<sigma> \<in> ftv (var_ty (Inr ?\<sigma>')) \<union> ftv (vimg ?\<theta> (Inr ?\<sigma>'))"
          using e'(3) by (simp only: eq_vars_Upair)
        then show False
          using other(1) etype2_elim[OF cond neq \<rho>''\<rho> \<sigma>, of "Inr ?\<sigma>'"] by (auto simp del: vimg_simps)
      qed
    qed
    moreover have "valid_vsubst (Inr \<sigma>) (vimg ?\<theta> (Inr \<sigma>))"
      using v\<theta> by (simp add: valid_esingle_iff valid_substD)
    moreover have "?e\<sigma> |\<in>| ?\<E>'"
      using E' by simp
    ultimately have "solved_in ?\<E>' (Inr \<sigma>) (vimg ?\<theta> (Inr \<sigma>))"
      by (simp add: solved_in_def del: vimg_simps)
    then show ?thesis
      by (auto simp: solved_vars_def)
  qed
  have old: "Inr \<sigma> \<notin> solved_vars (finsert e \<E>)" if "\<sigma> = \<rho> \<or> \<sigma> = \<rho>'" for \<sigma>
    using EtypeEtype2 \<rho>e that by (intro not_solved_var) auto
  have "eqs_vars ?\<E>' \<subseteq> eqs_vars (finsert e \<E>) \<union> {Inr \<rho>''}"
    using img N eqs_vars_eqs_subst_subset[of \<E> ?\<theta> "eqs_vars (finsert e \<E>) \<union> {Inr \<rho>''}"] by auto
  moreover have "solved_vars (finsert e \<E>) \<union> {Inr \<rho>, Inr \<rho>'} \<subseteq> solved_vars ?\<E>'"
    using sv new by blast
  moreover have "{Inr \<rho>, Inr \<rho>'} \<subseteq> eqs_vars (finsert e \<E>) - solved_vars (finsert e \<E>)"
    using \<rho>e old by auto
  ultimately have "unsolved ?\<E>' + card {Inr \<rho> :: tvar + evar, Inr \<rho>'} \<le> unsolved (finsert e \<E>) + card {Inr \<rho>'' :: tvar + evar}"
    by (intro unsolved_le) auto
  then show ?thesis
    using EtypeEtype2 neq by simp
qed

theorem Lemma_5_18:
  assumes "uinv S"
  shows "SN_at (\<Rrightarrow>\<^sub>u) S"
proof -
  let ?fs = "[\<lambda>S. unsolved (fst S), \<lambda>S. eqs_length (fst S)]"
  have "uinv S \<longrightarrow> SN_at (\<Rrightarrow>\<^sub>u) S" for S
  proof (induction S rule: wf_induct[OF wf_measures[of ?fs]])
    case (1 S)
    show ?case
    proof
      assume inv: "uinv S"
      show "SN_at (\<Rrightarrow>\<^sub>u) S"
      proof (rule SN_atI)
        fix S'
        assume step: "S \<Rrightarrow>\<^sub>u S'"
        have "uinv S'"
          using utr_uinv[OF step inv] by simp
        moreover have "(S', S) \<in> measures ?fs"
          using utr_decreases[OF step inv] by auto
        ultimately show "SN_at (\<Rrightarrow>\<^sub>u) S'"
          using 1 by blast
      qed
    qed
  qed
  then show ?thesis
    using assms by blast
qed

text \<open>The form of the text: no infinite transformation sequence starts from \<open>(\<E>, V)\<close>.\<close>

corollary Lemma_5_18':
  assumes "uinv (\<E>, V)"
  shows "\<not> (\<exists>f. f 0 = (\<E>, V) \<and> (\<forall>i. f i \<Rrightarrow>\<^sub>u f (Suc i)))"
  using Lemma_5_18[OF assms] by (simp add: SN_at_iff_no_chain)

subsection \<open>Lemma 5.19: extending a unifier along a step\<close>

lemma srestrict_self: "sdom \<theta> \<subseteq> V \<Longrightarrow> srestrict \<theta> V = \<theta>"
  by (rule srestrict_eqI) simp_all

lemma unifier_sagree:
  assumes "unifier \<theta>' \<E>" and "sagree \<theta> \<theta>' (eqs_vars \<E>)" and "valid_subst \<theta>"
  shows "unifier \<theta> \<E>"
proof -
  have "unifies \<theta> e" if e: "e |\<in>| \<E>" for e
  proof (cases e)
    case (Upair A B)
    have "ftv A \<subseteq> eqs_vars \<E>" and "ftv B \<subseteq> eqs_vars \<E>"
      using e Upair by (auto intro: eqs_varsI)
    then have "sagree \<theta> \<theta>' (ftv A)" and "sagree \<theta> \<theta>' (ftv B)"
      using sagree_mono[OF assms(2)] by blast+
    then have "tsubst \<theta> A = tsubst \<theta>' A" and "tsubst \<theta> B = tsubst \<theta>' B"
      by (simp_all add: tsubst_cong)
    moreover have "tsubst \<theta>' A = tsubst \<theta>' B"
      using assms(1) e Upair by (auto simp: unifier_def)
    ultimately show ?thesis
      using Upair by simp
  qed
  then show ?thesis
    using assms(3) by (simp add: unifier_def)
qed

text \<open>In a unified equation of the form of Tr Etype Etype2, the bindings of \<open>\<rho>\<^sup>\<theta>\<^sup>1\<close> and
  \<open>\<rho>'\<^sup>\<theta>\<^sup>1\<close> are those of \<open>{z:C}\<close> and \<open>{y:B}\<close> under \<open>\<theta>\<^sub>1\<close>, followed by a common tail (the proof
  of Lemma 5.19, note E9).\<close>

lemma etype2_common_tail:
  assumes v\<theta>: "valid_subst \<theta>" and vL: "valid_env (Env m \<rho>)" and vR: "valid_env (Env m' \<rho>')"
    and u: "esubst \<theta> (Env m \<rho>) = esubst \<theta> (Env m' \<rho>')"
  defines "T \<equiv> bdiff (ebinds (snd \<theta> \<rho>)) m'"
  shows "snd \<theta> \<rho> = Env (fmmap (tsubst \<theta>) (bdiff m' m) ++\<^sub>f T) (erow (snd \<theta> \<rho>))"
    and "snd \<theta> \<rho>' = Env (fmmap (tsubst \<theta>) (bdiff m m') ++\<^sub>f T) (erow (snd \<theta> \<rho>))"
    and "valid_env (Env T (erow (snd \<theta> \<rho>)))"
    and "fmdom T |\<inter>| (pvar \<rho> |\<union>| pvar \<rho>') = {||}"
    and "pvar \<rho> |\<union>| pvar \<rho>' |\<subseteq>| pvar (erow (snd \<theta> \<rho>))"
    and "fmlookup m x = Some A \<Longrightarrow> fmlookup m' x = Some A' \<Longrightarrow> tsubst \<theta> A = tsubst \<theta> A'"
proof -
  obtain n \<sigma> where n: "snd \<theta> \<rho> = Env n \<sigma>"
    by (cases "snd \<theta> \<rho>")
  obtain n' \<sigma>' where n': "snd \<theta> \<rho>' = Env n' \<sigma>'"
    by (cases "snd \<theta> \<rho>'")
  let ?f = "tsubst \<theta>"
  have eq: "fmmap ?f m ++\<^sub>f n = fmmap ?f m' ++\<^sub>f n'" and \<sigma>\<sigma>': "\<sigma> = \<sigma>'"
    using u n n' by simp_all
  have F: "fmlookup (fmmap ?f m ++\<^sub>f n) x = fmlookup (fmmap ?f m' ++\<^sub>f n') x" for x
    using eq by simp
  have dm: "x |\<notin>| fmdom n" if "x |\<in>| fmdom m" for x
    using valid_substD(3)[OF v\<theta>, of \<rho>] vL n that by auto
  have dm': "x |\<notin>| fmdom n'" if "x |\<in>| fmdom m'" for x
    using valid_substD(3)[OF v\<theta>, of \<rho>'] vR n' that by auto
  have T: "T = bdiff n m'"
    using n by (simp add: T_def)
  have a: "n = fmmap ?f (bdiff m' m) ++\<^sub>f bdiff n m'"
  proof (rule fmap_ext)
    fix x
    show "fmlookup n x = fmlookup (fmmap ?f (bdiff m' m) ++\<^sub>f bdiff n m') x"
    proof (cases "x |\<in>| fmdom n")
      case xn: True
      then have xm: "x |\<notin>| fmdom m"
        using dm by blast
      show ?thesis
      proof (cases "x |\<in>| fmdom m'")
        case xm': True
        then have "x |\<notin>| fmdom n'"
          using dm' by blast
        then have "fmlookup n x = fmlookup (fmmap ?f m') x"
          using F[of x] xn by simp
        then show ?thesis
          using xn xm xm' by (simp add: fmlookup_bdiff)
      next
        case False
        then show ?thesis
          using xn by (simp add: fmlookup_bdiff)
      qed
    next
      case xn: False
      then have n0: "fmlookup n x = None"
        by (rule fmdom_notD)
      show ?thesis
      proof (cases "x |\<in>| fmdom m")
        case True
        then show ?thesis
          using xn n0 by (simp add: fmlookup_bdiff)
      next
        case xm: False
        then have m0: "fmlookup m x = None"
          by (rule fmdom_notD)
        show ?thesis
        proof (cases "x |\<in>| fmdom m'")
          case xm': True
          then have "x |\<notin>| fmdom n'"
            using dm' by blast
          moreover obtain A' where "fmlookup m' x = Some A'"
            using xm' by (auto simp: fmlookup_dom_iff)
          ultimately show ?thesis
            using F[of x] xn m0 by simp
        next
          case xm': False
          then have "fmlookup m' x = None"
            by (rule fmdom_notD)
          then show ?thesis
            using xn n0 xm' by (simp add: fmlookup_bdiff)
        qed
      qed
    qed
  qed
  have b: "n' = fmmap ?f (bdiff m m') ++\<^sub>f bdiff n m'"
  proof (rule fmap_ext)
    fix x
    show "fmlookup n' x = fmlookup (fmmap ?f (bdiff m m') ++\<^sub>f bdiff n m') x"
    proof (cases "x |\<in>| fmdom n'")
      case xn': True
      then have xm': "x |\<notin>| fmdom m'"
        using dm' by blast
      have "fmlookup n' x = fmlookup (fmmap ?f m ++\<^sub>f n) x"
        using F[of x] xn' by simp
      then show ?thesis
        using xm' by (simp add: fmlookup_bdiff)
    next
      case xn': False
      then have n'0: "fmlookup n' x = None"
        by (rule fmdom_notD)
      show ?thesis
      proof (cases "x |\<in>| fmdom m'")
        case True
        then show ?thesis
          using n'0 by (simp add: fmlookup_bdiff)
      next
        case xm': False
        then have "fmlookup m' x = None"
          by (rule fmdom_notD)
        then have "fmlookup (fmmap ?f m ++\<^sub>f n) x = None"
          using F[of x] xn' by simp
        then show ?thesis
          using n'0 xm' by (simp add: fmlookup_bdiff split: if_splits)
      qed
    qed
  qed
  show "snd \<theta> \<rho> = Env (fmmap (tsubst \<theta>) (bdiff m' m) ++\<^sub>f T) (erow (snd \<theta> \<rho>))"
    using n a T by simp
  show "snd \<theta> \<rho>' = Env (fmmap (tsubst \<theta>) (bdiff m m') ++\<^sub>f T) (erow (snd \<theta> \<rho>))"
    using n n' b T \<sigma>\<sigma>' by simp
  have vn: "valid_env (Env n \<sigma>)"
    using valid_substD(2)[OF v\<theta>, of \<rho>] n by simp
  then show "valid_env (Env T (erow (snd \<theta> \<rho>)))"
    using n T by (auto simp: fmlookup_bdiff split: if_splits)
  have Tn: "x |\<in>| fmdom n" and Tn': "x |\<in>| fmdom n'" if "x |\<in>| fmdom T" for x
  proof -
    show "x |\<in>| fmdom n"
      using that T by auto
    have "fmlookup n' x = fmlookup T x"
      using that T b by (auto simp: fmlookup_dom_iff)
    then show "x |\<in>| fmdom n'"
      using that by (auto simp: fmlookup_dom_iff)
  qed
  have "x |\<notin>| pvar \<rho>" if "x |\<in>| fmdom n" for x
    using valid_substD(3)[OF v\<theta>, of \<rho>] n that by auto
  moreover have "x |\<notin>| pvar \<rho>'" if "x |\<in>| fmdom n'" for x
    using valid_substD(3)[OF v\<theta>, of \<rho>'] n' that by auto
  ultimately show "fmdom T |\<inter>| (pvar \<rho> |\<union>| pvar \<rho>') = {||}"
    using Tn Tn' by blast
  have "pvar \<rho> |\<subseteq>| pvar \<sigma>" and "pvar \<rho>' |\<subseteq>| pvar \<sigma>'"
    using valid_substD(4)[OF v\<theta>, of \<rho>] valid_substD(4)[OF v\<theta>, of \<rho>'] n n' by simp_all
  then show "pvar \<rho> |\<union>| pvar \<rho>' |\<subseteq>| pvar (erow (snd \<theta> \<rho>))"
    using n \<sigma>\<sigma>' by auto
  assume A: "fmlookup m x = Some A" and A': "fmlookup m' x = Some A'"
  have "x |\<notin>| fmdom n" and "x |\<notin>| fmdom n'"
    using dm dm' A A' by (auto intro: fmdomI)
  then show "tsubst \<theta> A = tsubst \<theta> A'"
    using F[of x] A A' by (simp add: fmdom_notD)
qed

text \<open>The key computation of the proof of Lemma 5.19: \<open>\<theta>\<^sub>2\<close> maps \<open>\<rho>\<close> to the same environment
  type as \<open>\<theta>\<close> followed by \<open>\<theta>\<^sub>2\<close>.\<close>

lemma etype2_extend_single:
  assumes \<theta>2: "\<theta>2 = (fst \<theta>1, (snd \<theta>1)(\<rho>'' := Env T \<sigma>))"
    and a: "snd \<theta>1 \<rho>a = Env (fmmap (tsubst \<theta>1) X ++\<^sub>f T) \<sigma>"
    and fX: "\<And>x B. fmlookup X x = Some B \<Longrightarrow> Inr \<rho>'' \<notin> ftv B"
    and fY: "Inr \<rho>'' \<notin> ftv Y"
  shows "tsubst \<theta>2 (tsubst (esingle \<rho>a (Env X \<rho>'')) Y) = tsubst \<theta>1 Y"
proof -
  have agree: "tsubst \<theta>2 B = tsubst \<theta>1 B" if "Inr \<rho>'' \<notin> ftv B" for B
    using that by (intro tsubst_cong) (auto simp: sagree_def \<theta>2)
  have X: "fmmap (tsubst \<theta>2) X = fmmap (tsubst \<theta>1) X"
  proof (rule fmap.map_cong0)
    fix B
    assume "B \<in> fmran' X"
    then obtain x where "fmlookup X x = Some B"
      by (auto simp: fmlookup_ran'_iff)
    then show "tsubst \<theta>2 B = tsubst \<theta>1 B"
      by (rule agree[OF fX])
  qed
  have "tsubst (esingle \<rho>a (Env X \<rho>'') \<circ>\<^sub>s \<theta>2) Y = tsubst \<theta>1 Y"
  proof (rule tsubst_cong)
    show "sagree (esingle \<rho>a (Env X \<rho>'') \<circ>\<^sub>s \<theta>2) \<theta>1 (ftv Y)"
      unfolding sagree_vimg
    proof
      fix u
      assume uY: "u \<in> ftv Y"
      show "vimg (esingle \<rho>a (Env X \<rho>'') \<circ>\<^sub>s \<theta>2) u = vimg \<theta>1 u"
      proof (cases "u = Inr \<rho>a")
        case True
        have "vimg (esingle \<rho>a (Env X \<rho>'') \<circ>\<^sub>s \<theta>2) u = tsubst \<theta>2 (vimg (esingle \<rho>a (Env X \<rho>'')) u)"
          by (rule vimg_scomp)
        also have "\<dots> = tsubst \<theta>2 (TEnv (Env X \<rho>''))"
          using True by (simp add: vimg_esingle)
        also have "\<dots> = TEnv (Env (fmmap (tsubst \<theta>1) X ++\<^sub>f T) \<sigma>)"
          using X by (simp add: \<theta>2)
        also have "\<dots> = vimg \<theta>1 u"
          using True a by simp
        finally show ?thesis .
      next
        case False
        have "u \<noteq> Inr \<rho>''"
          using uY fY by auto
        have "vimg (esingle \<rho>a (Env X \<rho>'') \<circ>\<^sub>s \<theta>2) u = tsubst \<theta>2 (vimg (esingle \<rho>a (Env X \<rho>'')) u)"
          by (rule vimg_scomp)
        also have "\<dots> = vimg \<theta>2 u"
          using False by (simp add: vimg_esingle)
        also have "\<dots> = vimg \<theta>1 u"
          using \<open>u \<noteq> Inr \<rho>''\<close> by (cases u) (simp_all add: \<theta>2)
        finally show ?thesis .
      qed
    qed
  qed
  then show ?thesis
    by (simp add: tsubst_scomp)
qed

theorem Lemma_5_19:
  assumes step: "(\<E>\<^sub>1, V\<^sub>1) \<Rrightarrow>\<^sub>u (\<E>\<^sub>2, V\<^sub>2)" and inv: "uinv (\<E>\<^sub>1, V\<^sub>1)"
    and u: "unifier \<theta>\<^sub>1 \<E>\<^sub>1" and dom: "sdom \<theta>\<^sub>1 \<subseteq> fset V\<^sub>1"
  shows "\<exists>\<theta>\<^sub>2. unifier \<theta>\<^sub>2 \<E>\<^sub>2 \<and> sdom \<theta>\<^sub>2 \<subseteq> fset V\<^sub>2 \<and> srestrict \<theta>\<^sub>2 (fset V\<^sub>1) = \<theta>\<^sub>1"
  using step
proof cases
  case (TvarTvar e \<alpha>)
  then show ?thesis
    using u dom by (intro exI[of _ \<theta>\<^sub>1]) (auto simp: srestrict_self)
next
  case (TvarType e \<alpha> A \<E>)
  have ue: "unifies \<theta>\<^sub>1 e" and uE: "unifier \<theta>\<^sub>1 \<E>"
    using u TvarType(1) by simp_all
  have "fst \<theta>\<^sub>1 \<alpha> = tsubst \<theta>\<^sub>1 A"
    using ue \<open>e = Upair (TVar \<alpha>) A\<close> by simp
  then have "tsingle \<alpha> A \<circ>\<^sub>s \<theta>\<^sub>1 = \<theta>\<^sub>1"
    by (intro scomp_tsingle_absorb) simp
  then have "unifier \<theta>\<^sub>1 \<E>\<^sub>2"
    using TvarType(2) ue uE by (simp add: unifier_eqs_subst_absorb)
  then show ?thesis
    using dom TvarType by (intro exI[of _ \<theta>\<^sub>1]) (auto simp: srestrict_self)
next
  case (FunFun e A B C D \<E>)
  then show ?thesis
    using u dom by (intro exI[of _ \<theta>\<^sub>1]) (auto simp: srestrict_self)
next
  case (EvarEvar e \<rho>)
  then show ?thesis
    using u dom by (intro exI[of _ \<theta>\<^sub>1]) (auto simp: srestrict_self)
next
  case (EvarEtype e \<rho> E \<E>)
  have ue: "unifies \<theta>\<^sub>1 e" and uE: "unifier \<theta>\<^sub>1 \<E>"
    using u EvarEtype(1) by simp_all
  have "snd \<theta>\<^sub>1 \<rho> = esubst \<theta>\<^sub>1 E"
    using ue \<open>e = Upair (TEnv (Env fmempty \<rho>)) (TEnv E)\<close> by simp
  then have "esingle \<rho> E \<circ>\<^sub>s \<theta>\<^sub>1 = \<theta>\<^sub>1"
    by (intro scomp_esingle_absorb) simp
  then have "unifier \<theta>\<^sub>1 \<E>\<^sub>2"
    using EvarEtype(2) ue uE by (simp add: unifier_eqs_subst_absorb)
  then show ?thesis
    using dom EvarEtype by (intro exI[of _ \<theta>\<^sub>1]) (auto simp: srestrict_self)
next
  case (EtypeEtype1 e m \<rho> m' \<E>)
  have vL: "valid_env (Env m \<rho>)" and vR: "valid_env (Env m' \<rho>)"
    using inv EtypeEtype1 by auto
  have eq: "esubst \<theta>\<^sub>1 (Env m \<rho>) = esubst \<theta>\<^sub>1 (Env m' \<rho>)"
    using u EtypeEtype1 by simp
  have v: "valid_subst \<theta>\<^sub>1"
    using u by (rule unifier_valid)
  have "unifier \<theta>\<^sub>1 (pair_eqs m m')"
  proof -
    have "tsubst \<theta>\<^sub>1 A = tsubst \<theta>\<^sub>1 A'" if "fmlookup m x = Some A" and "fmlookup m' x = Some A'" for x A A'
    proof -
      have l1: "elookup (esubst \<theta>\<^sub>1 (Env m \<rho>)) x = Some (tsubst \<theta>\<^sub>1 A)"
        using elookup_esubst_valid[OF v vL] that(1) by simp
      have l2: "elookup (esubst \<theta>\<^sub>1 (Env m' \<rho>)) x = Some (tsubst \<theta>\<^sub>1 A')"
        using elookup_esubst_valid[OF v vR] that(2) by simp
      have "Some (tsubst \<theta>\<^sub>1 A) = Some (tsubst \<theta>\<^sub>1 A')"
        using l1[unfolded eq] l2 by (rule trans[OF sym])
      then show ?thesis
        by simp
    qed
    then show ?thesis
      using v by (auto simp: unifier_def fmember_pair_eqs)
  qed
  then show ?thesis
    using u dom EtypeEtype1 by (intro exI[of _ \<theta>\<^sub>1]) (auto simp: srestrict_self)
next
  case (EtypeEtype2 e m \<rho> m' \<rho>' \<E> \<rho>'')
  let ?\<theta> = "etype2_subst m \<rho> m' \<rho>' \<rho>''"
  have vL: "valid_env (Env m \<rho>)" and vR: "valid_env (Env m' \<rho>')" and v\<E>V: "eqs_vars \<E> \<subseteq> fset V\<^sub>1"
    and LV: "ftv_env (Env m \<rho>) \<subseteq> fset V\<^sub>1" and RV: "ftv_env (Env m' \<rho>') \<subseteq> fset V\<^sub>1"
    using inv EtypeEtype2 by (auto simp del: ftv_env.simps)
  have cond: "etype2_cond m \<rho> m' \<rho>'" and neq: "\<rho> \<noteq> \<rho>'" and fresh: "Inr \<rho>'' \<notin> fset V\<^sub>1"
    and pv: "pvar \<rho>'' = pvar \<rho> |\<union>| pvar \<rho>'"
    using EtypeEtype2 by simp_all
  have v1: "valid_subst \<theta>\<^sub>1"
    using u by (rule unifier_valid)
  have ue: "esubst \<theta>\<^sub>1 (Env m \<rho>) = esubst \<theta>\<^sub>1 (Env m' \<rho>')" and uE: "unifier \<theta>\<^sub>1 \<E>"
    using u EtypeEtype2 by simp_all
  define T where "T = bdiff (ebinds (snd \<theta>\<^sub>1 \<rho>)) m'"
  define \<sigma> where "\<sigma> = erow (snd \<theta>\<^sub>1 \<rho>)"
  have a: "snd \<theta>\<^sub>1 \<rho> = Env (fmmap (tsubst \<theta>\<^sub>1) (bdiff m' m) ++\<^sub>f T) \<sigma>"
    and b: "snd \<theta>\<^sub>1 \<rho>' = Env (fmmap (tsubst \<theta>\<^sub>1) (bdiff m m') ++\<^sub>f T) \<sigma>"
    and vT: "valid_env (Env T \<sigma>)" and dT: "fmdom T |\<inter>| (pvar \<rho> |\<union>| pvar \<rho>') = {||}"
    and p\<sigma>: "pvar \<rho> |\<union>| pvar \<rho>' |\<subseteq>| pvar \<sigma>"
    and common: "\<And>x A A'. fmlookup m x = Some A \<Longrightarrow> fmlookup m' x = Some A' \<Longrightarrow>
      tsubst \<theta>\<^sub>1 A = tsubst \<theta>\<^sub>1 A'"
    using etype2_common_tail[OF v1 vL vR ue] by (simp_all add: T_def \<sigma>_def)
  define \<theta>\<^sub>2 where "\<theta>\<^sub>2 = (fst \<theta>\<^sub>1, (snd \<theta>\<^sub>1)(\<rho>'' := Env T \<sigma>))"
  have \<rho>''L: "Inr \<rho>'' \<notin> ftv_env (Env m \<rho>)" and \<rho>''R: "Inr \<rho>'' \<notin> ftv_env (Env m' \<rho>')"
    using LV RV fresh by blast+
  have \<rho>''\<rho>: "\<rho>'' \<noteq> \<rho>" "\<rho>'' \<noteq> \<rho>'"
    using \<rho>''L \<rho>''R by auto
  have agree: "sagree \<theta>\<^sub>2 \<theta>\<^sub>1 (fset V\<^sub>1)"
    using fresh by (auto simp: sagree_def \<theta>\<^sub>2_def)
  have v2: "valid_subst \<theta>\<^sub>2"
  proof -
    have "valid_subst (esingle \<rho>'' (Env T \<sigma>))"
      using vT dT p\<sigma> pv by (auto simp: valid_esingle_iff)
    then have e: "valid_env (Env T \<sigma>)" "edom (Env T \<sigma>) |\<inter>| pvar \<rho>'' = {||}"
      "pvar \<rho>'' |\<subseteq>| pvar (erow (Env T \<sigma>))"
      by (simp_all add: valid_esingle_iff del: valid_env_iff)
    have "sdom \<theta>\<^sub>2 \<subseteq> insert (Inr \<rho>'') (sdom \<theta>\<^sub>1)"
      by (auto simp: sdom_def \<theta>\<^sub>2_def split: if_splits)
    then have "finite (sdom \<theta>\<^sub>2)"
      using finite_subset valid_substD(5)[OF v1] by auto
    then show ?thesis
      using v1 e unfolding valid_subst_def \<theta>\<^sub>2_def by (auto simp del: valid_env_iff)
  qed
  have Bfree: "Inr \<rho>'' \<notin> ftv B" if "fmlookup (bdiff m m') y = Some B" for y B
    using \<rho>''L ftv_sub_ftv_env_lookup[of m y B \<rho>] bdiff_SomeD[OF that] by blast
  have Cfree: "Inr \<rho>'' \<notin> ftv C" if "fmlookup (bdiff m' m) z = Some C" for z C
    using \<rho>''R ftv_sub_ftv_env_lookup[of m' z C \<rho>'] bdiff_SomeD[OF that] by blast
  have absorb: "?\<theta> \<circ>\<^sub>s \<theta>\<^sub>2 = \<theta>\<^sub>2"
  proof (rule scomp_absorb)
    fix v
    assume "v \<in> sdom ?\<theta>"
    then have "v = Inr \<rho> \<or> v = Inr \<rho>'"
      using sdom_etype2_subst by blast
    then show "tsubst \<theta>\<^sub>2 (vimg ?\<theta> v) = vimg \<theta>\<^sub>2 v"
    proof
      assume v: "v = Inr \<rho>"
      have C: "fmmap (tsubst \<theta>\<^sub>2) (fmmap (tsubst (esingle \<rho>' (Env (bdiff m m') \<rho>''))) (bdiff m' m)) =
          fmmap (tsubst \<theta>\<^sub>1) (bdiff m' m)"
        unfolding fmap.map_comp
      proof (rule fmap.map_cong0)
        fix C
        assume "C \<in> fmran' (bdiff m' m)"
        then obtain z where z: "fmlookup (bdiff m' m) z = Some C"
          by (auto simp: fmlookup_ran'_iff)
        show "(tsubst \<theta>\<^sub>2 \<circ> tsubst (esingle \<rho>' (Env (bdiff m m') \<rho>''))) C = tsubst \<theta>\<^sub>1 C"
          using etype2_extend_single[OF \<theta>\<^sub>2_def b Bfree Cfree[OF z]] by simp
      qed
      have "tsubst \<theta>\<^sub>2 (vimg ?\<theta> v) =
          TEnv (Env (fmmap (tsubst \<theta>\<^sub>2) (fmmap (tsubst (esingle \<rho>' (Env (bdiff m m') \<rho>''))) (bdiff m' m)) ++\<^sub>f T) \<sigma>)"
        using v neq by (simp add: etype2_subst_apply \<theta>\<^sub>2_def)
      also have "\<dots> = vimg \<theta>\<^sub>2 v"
        using C a v \<rho>''\<rho> by (simp add: \<theta>\<^sub>2_def)
      finally show ?thesis .
    next
      assume v: "v = Inr \<rho>'"
      have B: "fmmap (tsubst \<theta>\<^sub>2) (fmmap (tsubst (esingle \<rho> (Env (bdiff m' m) \<rho>''))) (bdiff m m')) =
          fmmap (tsubst \<theta>\<^sub>1) (bdiff m m')"
        unfolding fmap.map_comp
      proof (rule fmap.map_cong0)
        fix B
        assume "B \<in> fmran' (bdiff m m')"
        then obtain y where y: "fmlookup (bdiff m m') y = Some B"
          by (auto simp: fmlookup_ran'_iff)
        show "(tsubst \<theta>\<^sub>2 \<circ> tsubst (esingle \<rho> (Env (bdiff m' m) \<rho>''))) B = tsubst \<theta>\<^sub>1 B"
          using etype2_extend_single[OF \<theta>\<^sub>2_def a Cfree Bfree[OF y]] by simp
      qed
      have "tsubst \<theta>\<^sub>2 (vimg ?\<theta> v) =
          TEnv (Env (fmmap (tsubst \<theta>\<^sub>2) (fmmap (tsubst (esingle \<rho> (Env (bdiff m' m) \<rho>''))) (bdiff m m')) ++\<^sub>f T) \<sigma>)"
        using v by (simp add: etype2_subst_apply \<theta>\<^sub>2_def)
      also have "\<dots> = vimg \<theta>\<^sub>2 v"
        using B b v \<rho>''\<rho> by (simp add: \<theta>\<^sub>2_def)
      finally show ?thesis .
    qed
  qed
  have "unifier \<theta>\<^sub>2 \<E>"
    using uE sagree_mono[OF agree v\<E>V] v2 by (rule unifier_sagree)
  then have u2E: "unifier \<theta>\<^sub>2 (eqs_subst ?\<theta> \<E>)"
    by (simp add: unifier_eqs_subst_absorb[OF absorb])
  have P1: "unifier \<theta>\<^sub>1 (pair_eqs m m')"
  proof -
    have "unifies \<theta>\<^sub>1 e'" if h: "e' |\<in>| pair_eqs m m'" for e'
    proof -
      obtain x A A' where "fmlookup m x = Some A" and "fmlookup m' x = Some A'" and "e' = Upair A A'"
        using h unfolding fmember_pair_eqs by blast
      then show ?thesis
        using common by simp
    qed
    then show ?thesis
      using v1 by (simp add: unifier_def)
  qed
  have PV: "eqs_vars (pair_eqs m m') \<subseteq> fset V\<^sub>1"
    using eqs_vars_pair_eqs[of m m' \<rho> \<rho>'] LV RV by blast
  have "unifier \<theta>\<^sub>2 (pair_eqs m m')"
    using P1 sagree_mono[OF agree PV] v2 by (rule unifier_sagree)
  then have u2P: "unifier \<theta>\<^sub>2 (eqs_subst ?\<theta> (pair_eqs m m'))"
    by (simp add: unifier_eqs_subst_absorb[OF absorb])
  have u2v: "unifies \<theta>\<^sub>2 (Upair (var_ty (Inr \<sigma>')) (vimg ?\<theta> (Inr \<sigma>')))" for \<sigma>'
  proof -
    have "tsubst \<theta>\<^sub>2 (vimg ?\<theta> (Inr \<sigma>')) = vimg (?\<theta> \<circ>\<^sub>s \<theta>\<^sub>2) (Inr \<sigma>')"
      by (rule vimg_scomp[symmetric])
    also have "\<dots> = vimg \<theta>\<^sub>2 (Inr \<sigma>')"
      by (simp only: absorb)
    finally show ?thesis
      unfolding unifies_Upair tsubst_var_ty by (rule sym)
  qed
  have \<E>\<^sub>2: "\<E>\<^sub>2 = eqs_subst ?\<theta> \<E> |\<union>| (eqs_subst ?\<theta> (pair_eqs m m') |\<union>|
      {|Upair (var_ty (Inr \<rho>)) (vimg ?\<theta> (Inr \<rho>)), Upair (var_ty (Inr \<rho>')) (vimg ?\<theta> (Inr \<rho>'))|})"
    using EtypeEtype2(2) etype2_eqs_vimg[OF cond neq, of \<rho>''] by simp
  have "unifier \<theta>\<^sub>2 \<E>\<^sub>2"
    unfolding \<E>\<^sub>2 unifier_funion unifier_finsert unifier_fempty
    using u2E u2P u2v[of \<rho>] u2v[of \<rho>'] v2 by blast
  moreover have "sdom \<theta>\<^sub>2 \<subseteq> fset V\<^sub>2"
  proof -
    have "sdom \<theta>\<^sub>2 \<subseteq> insert (Inr \<rho>'') (sdom \<theta>\<^sub>1)"
      by (auto simp: sdom_def \<theta>\<^sub>2_def split: if_splits)
    then show ?thesis
      using dom \<open>V\<^sub>2 = finsert (Inr \<rho>'') V\<^sub>1\<close> by auto
  qed
  moreover have "srestrict \<theta>\<^sub>2 (fset V\<^sub>1) = \<theta>\<^sub>1"
    using agree dom by (rule srestrict_eqI)
  ultimately show ?thesis
    by blast
qed

text \<open>Lemma 5.19: in particular, \<open>\<theta>\<^sub>2\<close> is an extension of \<open>\<theta>\<^sub>1\<close>.\<close>

corollary Lemma_5_19_extends:
  assumes "(\<E>\<^sub>1, V\<^sub>1) \<Rrightarrow>\<^sub>u (\<E>\<^sub>2, V\<^sub>2)" and "uinv (\<E>\<^sub>1, V\<^sub>1)"
    and "unifier \<theta>\<^sub>1 \<E>\<^sub>1" and "sdom \<theta>\<^sub>1 \<subseteq> fset V\<^sub>1"
  obtains \<theta>\<^sub>2 where "unifier \<theta>\<^sub>2 \<E>\<^sub>2" and "sdom \<theta>\<^sub>2 \<subseteq> fset V\<^sub>2"
    and "srestrict \<theta>\<^sub>2 (fset V\<^sub>1) = \<theta>\<^sub>1" and "sextends \<theta>\<^sub>2 \<theta>\<^sub>1"
proof -
  obtain \<theta>\<^sub>2 where u: "unifier \<theta>\<^sub>2 \<E>\<^sub>2" and d: "sdom \<theta>\<^sub>2 \<subseteq> fset V\<^sub>2"
    and r: "srestrict \<theta>\<^sub>2 (fset V\<^sub>1) = \<theta>\<^sub>1"
    using Lemma_5_19[OF assms] by blast
  have "sagree \<theta>\<^sub>1 \<theta>\<^sub>2 (fset V\<^sub>1)"
    using sagree_srestrict[of \<theta>\<^sub>2 "fset V\<^sub>1"] unfolding r .
  then have "sagree \<theta>\<^sub>2 \<theta>\<^sub>1 (fset V\<^sub>1)"
    by (rule sagree_sym)
  then have "sextends \<theta>\<^sub>2 \<theta>\<^sub>1"
    using assms(4) by (rule sextends_if_sagree)
  then show thesis
    using that u d r by blast
qed

subsection \<open>Theorem 5.20: completeness of unification\<close>

lemma utr_steps_extend:
  assumes "S \<Rrightarrow>\<^sub>u\<^sup>* S'" and "uinv S" and "unifier \<theta> (fst S)" and "sdom \<theta> \<subseteq> fset (snd S)"
  shows "\<exists>\<theta>'. unifier \<theta>' (fst S') \<and> sdom \<theta>' \<subseteq> fset (snd S') \<and> sagree \<theta>' \<theta> (fset (snd S))"
  using assms(1)
proof (induction rule: rtranclp_induct)
  case base
  show ?case
    using assms(3,4) sagree_refl by blast
next
  case (step S1 S2)
  obtain \<theta>1 where u1: "unifier \<theta>1 (fst S1)" and d1: "sdom \<theta>1 \<subseteq> fset (snd S1)"
    and a1: "sagree \<theta>1 \<theta> (fset (snd S))"
    using step.IH by blast
  have inv1: "uinv S1" and VS1: "fset (snd S) \<subseteq> fset (snd S1)"
    using utr_steps_uinv[OF step.hyps(1) assms(2)] by simp_all
  obtain \<E>1 V1 \<E>2 V2 where S1: "S1 = (\<E>1, V1)" and S2: "S2 = (\<E>2, V2)"
    by (cases S1; cases S2)
  obtain \<theta>2 where u2: "unifier \<theta>2 \<E>2" and d2: "sdom \<theta>2 \<subseteq> fset V2"
    and r2: "srestrict \<theta>2 (fset V1) = \<theta>1"
    using Lemma_5_19[of \<E>1 V1 \<E>2 V2 \<theta>1] step.hyps(2) inv1 u1 d1 S1 S2 by auto
  have "sagree \<theta>2 \<theta>1 (fset V1)"
    using sagree_srestrict[of \<theta>2 "fset V1"] r2 by (simp add: sagree_sym)
  then have "sagree \<theta>2 \<theta> (fset (snd S))"
    using a1 VS1 S1 by (auto intro: sagree_trans sagree_mono)
  then show ?case
    using u2 d2 S2 by (intro exI[of _ \<theta>2]) simp
qed

theorem Theorem_5_20:
  assumes "uinv (\<E>, V)" and "unifier \<theta> \<E>" and "sdom \<theta> \<subseteq> fset V"
  shows "SN_at (\<Rrightarrow>\<^sub>u) (\<E>, V)"
    and "(\<E>, V) \<Rrightarrow>\<^sub>u\<^sup>* (\<E>\<^sub>0, V\<^sub>0) \<Longrightarrow> normal (\<Rrightarrow>\<^sub>u) (\<E>\<^sub>0, V\<^sub>0) \<Longrightarrow> solved \<E>\<^sub>0"
    and "(\<E>, V) \<Rrightarrow>\<^sub>u\<^sup>* (\<E>\<^sub>0, V\<^sub>0) \<Longrightarrow> normal (\<Rrightarrow>\<^sub>u) (\<E>\<^sub>0, V\<^sub>0) \<Longrightarrow> represents \<sigma> \<E>\<^sub>0 \<Longrightarrow>
      \<exists>\<tau>. valid_subst \<tau> \<and> \<theta> = srestrict (srestrict \<sigma> (fset V) \<circ>\<^sub>s \<tau>) (fset V)"
proof -
  show "SN_at (\<Rrightarrow>\<^sub>u) (\<E>, V)"
    using assms(1) by (rule Lemma_5_18)
next
  assume steps: "(\<E>, V) \<Rrightarrow>\<^sub>u\<^sup>* (\<E>\<^sub>0, V\<^sub>0)" and nf: "normal (\<Rrightarrow>\<^sub>u) (\<E>\<^sub>0, V\<^sub>0)"
  have "\<exists>\<theta>'. unifier \<theta>' \<E>\<^sub>0 \<and> sdom \<theta>' \<subseteq> fset V\<^sub>0 \<and> sagree \<theta>' \<theta> (fset V)"
    using utr_steps_extend[OF steps assms(1)] assms(2,3) by simp
  then obtain \<theta>' where "unifier \<theta>' \<E>\<^sub>0"
    by blast
  moreover have "valid_eqs \<E>\<^sub>0"
    using utr_steps_uinv[OF steps] assms(1) by simp
  ultimately show "solved \<E>\<^sub>0"
    using nf by (intro Corollary_5_14)
next
  assume steps: "(\<E>, V) \<Rrightarrow>\<^sub>u\<^sup>* (\<E>\<^sub>0, V\<^sub>0)" and nf: "normal (\<Rrightarrow>\<^sub>u) (\<E>\<^sub>0, V\<^sub>0)" and r: "represents \<sigma> \<E>\<^sub>0"
  have "\<exists>\<theta>'. unifier \<theta>' \<E>\<^sub>0 \<and> sdom \<theta>' \<subseteq> fset V\<^sub>0 \<and> sagree \<theta>' \<theta> (fset V)"
    using utr_steps_extend[OF steps assms(1)] assms(2,3) by simp
  then obtain \<theta>' where u': "unifier \<theta>' \<E>\<^sub>0" and a': "sagree \<theta>' \<theta> (fset V)"
    by blast
  have absorb: "\<sigma> \<circ>\<^sub>s \<theta>' = \<theta>'"
    using r u' by (rule represents_absorb)
  have "\<theta> = srestrict (srestrict \<sigma> (fset V) \<circ>\<^sub>s \<theta>') (fset V)"
  proof (rule subst_eqI)
    fix v
    show "vimg \<theta> v = vimg (srestrict (srestrict \<sigma> (fset V) \<circ>\<^sub>s \<theta>') (fset V)) v"
    proof (cases "v \<in> fset V")
      case True
      have "vimg (srestrict (srestrict \<sigma> (fset V) \<circ>\<^sub>s \<theta>') (fset V)) v = tsubst \<theta>' (vimg \<sigma> v)"
        using True by (simp add: vimg_srestrict)
      also have "\<dots> = vimg (\<sigma> \<circ>\<^sub>s \<theta>') v"
        by simp
      also have "\<dots> = vimg \<theta>' v"
        by (simp only: absorb)
      also have "\<dots> = vimg \<theta> v"
        using a' True by (simp add: sagree_vimg)
      finally show ?thesis
        by simp
    next
      case False
      then have "vimg \<theta> v = var_ty v"
        using assms(3) by (auto simp: in_sdom_vimg)
      then show ?thesis
        using False by (simp add: vimg_srestrict)
    qed
  qed
  moreover have "valid_subst \<theta>'"
    using u' by (rule unifier_valid)
  ultimately show "\<exists>\<tau>. valid_subst \<tau> \<and> \<theta> = srestrict (srestrict \<sigma> (fset V) \<circ>\<^sub>s \<tau>) (fset V)"
    by blast
qed

text \<open>In the words of the text: \<open>\<E>\<^sub>0|\<^sub>V\<close> is more general than \<open>\<theta>\<close> on \<open>V\<close> (Definition 5.7).\<close>

corollary Theorem_5_20_more_general_on:
  assumes "uinv (\<E>, V)" and "unifier \<theta> \<E>" and "sdom \<theta> \<subseteq> fset V"
    and "(\<E>, V) \<Rrightarrow>\<^sub>u\<^sup>* (\<E>\<^sub>0, V\<^sub>0)" and "normal (\<Rrightarrow>\<^sub>u) (\<E>\<^sub>0, V\<^sub>0)" and "represents \<sigma> \<E>\<^sub>0"
  shows "more_general_on (srestrict \<sigma> (fset V)) \<theta> (fset V)"
proof -
  obtain \<tau> where v: "valid_subst \<tau>" and eq: "\<theta> = srestrict (srestrict \<sigma> (fset V) \<circ>\<^sub>s \<tau>) (fset V)"
    using Theorem_5_20(3)[OF assms(1-3) assms(4-6)] by blast
  have "srestrict \<theta> (fset V) = \<theta>"
    using assms(3) by (rule srestrict_self)
  then have "srestrict \<theta> (fset V) = srestrict (srestrict \<sigma> (fset V) \<circ>\<^sub>s \<tau>) (fset V)"
    using eq by (rule trans)
  with v show ?thesis
    unfolding more_general_on_def by blast
qed

subsection \<open>Lemma 5.11: Tr Etype Etype0\<close>

text \<open>
  Tr Etype Etype0 as a relation of its own, with the split of Tr Etype Etype2 (the variables
  bound on both sides), and the rule Tr Evar Etype on its own.  The text states Tr Etype Etype0
  without the PVar conditions, so it also allows other splits.  The counterexample below is
  stated for this split; its argument is the same for the others.
\<close>

inductive etype0 :: "teqs \<times> (tvar + evar) fset \<Rightarrow> teqs \<times> (tvar + evar) fset \<Rightarrow> bool" where
  "e = Upair (TEnv (Env m \<rho>)) (TEnv (Env m' \<rho>')) \<Longrightarrow> e |\<notin>| \<E> \<Longrightarrow> Inr \<rho>'' |\<notin>| V \<Longrightarrow>
    pvar \<rho>'' = pvar \<rho> |\<union>| pvar \<rho>' \<Longrightarrow>
    etype0 (finsert e \<E>, V)
      (\<E> |\<union>| pair_eqs m m' |\<union>|
        {|Upair (TEnv (Env fmempty \<rho>)) (TEnv (Env (bdiff m' m) \<rho>'')),
          Upair (TEnv (Env fmempty \<rho>')) (TEnv (Env (bdiff m m') \<rho>''))|},
       finsert (Inr \<rho>'') V)"

inductive evar_etype :: "teqs \<times> (tvar + evar) fset \<Rightarrow> teqs \<times> (tvar + evar) fset \<Rightarrow> bool" where
  "e = Upair (TEnv (Env fmempty \<rho>)) (TEnv E) \<Longrightarrow> e |\<notin>| \<E> \<Longrightarrow> \<not> eq_solved (finsert e \<E>) e \<Longrightarrow>
    valid_subst (esingle \<rho> E) \<Longrightarrow> Inr \<rho> \<notin> ftv_env E \<Longrightarrow>
    evar_etype (finsert e \<E>, V) (finsert e (eqs_subst (esingle \<rho> E) \<E>), V)"

lemma evar_etype_utr: "evar_etype S S' \<Longrightarrow> S \<Rrightarrow>\<^sub>u S'"
  by (induction rule: evar_etype.induct) (rule utr.EvarEtype)

text \<open>A Tr Evar Etype step, or no step if the equation is already solved in the intended
  orientation.  Then its variable occurs nowhere else, and the substitution changes nothing.\<close>

lemma evar_etype_or_skip:
  assumes e: "e = Upair (TEnv (Env fmempty \<rho>)) (TEnv E)" and ein: "e |\<in>| \<E>"
    and v: "valid_subst (esingle \<rho> E)" and occ: "Inr \<rho> \<notin> ftv_env E"
    and other: "\<And>v T. e = Upair (var_ty v) T \<Longrightarrow> v \<noteq> Inr \<rho> \<Longrightarrow> \<not> solved_in \<E> v T"
  shows "evar_etype\<^sup>=\<^sup>= (\<E>, V) (finsert e (eqs_subst (esingle \<rho> E) (\<E> |-| {|e|})), V)"
proof -
  have \<E>: "finsert e (\<E> |-| {|e|}) = \<E>"
    using ein by auto
  show ?thesis
  proof (cases "eq_solved \<E> e")
    case False
    have "evar_etype (finsert e (\<E> |-| {|e|}), V) (finsert e (eqs_subst (esingle \<rho> E) (\<E> |-| {|e|})), V)"
      using e v occ False \<E> by (intro evar_etype.intros) simp_all
    then show ?thesis
      using \<E> by simp
  next
    case True
    then obtain v T where eT: "e = Upair (var_ty v) T" and s: "solved_in \<E> v T"
      by (auto simp: eq_solved_def)
    have "v = Inr \<rho>"
      using other[OF eT] s by blast
    then have T: "T = TEnv E"
      using eT e occ by auto
    have "Inr \<rho> \<notin> eqs_vars (\<E> |-| {|e|})"
      using s \<open>v = Inr \<rho>\<close> T e by (simp add: solved_in_def)
    then have "eqs_subst (esingle \<rho> E) (\<E> |-| {|e|}) = \<E> |-| {|e|}"
      using sdom_esingle[of \<rho> E] by (intro eqs_subst_idle) blast
    then show ?thesis
      using \<E> by simp
  qed
qed

text \<open>Two facts about sets of equations, used with the large equations of Lemma 5.11 kept
  folded.\<close>

lemma fmember_finsert_eqs_subst:
  "x |\<in>| finsert a (eqs_subst \<tau> (B |-| {|a|})) \<longleftrightarrow> x = a \<or> (\<exists>y. (y |\<in>| B \<and> y \<noteq> a) \<and> x = eq_subst \<tau> y)"
  by (auto simp: fmember_eqs_subst)

lemma members_two_steps:
  assumes "a \<noteq> b" and "eq_subst \<sigma> c = a" and "\<And>z. eq_subst \<tau> (eq_subst \<sigma> z) = eq_subst \<theta> z"
  shows "(x = a \<or> (\<exists>y. ((y = b \<or> (\<exists>z. (z = c \<or> z |\<in>| D) \<and> y = eq_subst \<sigma> z)) \<and> y \<noteq> a) \<and>
      x = eq_subst \<tau> y)) \<longleftrightarrow>
    (x = a \<or> x = eq_subst \<tau> b \<or> (\<exists>z. z |\<in>| D \<and> eq_subst \<sigma> z \<noteq> a \<and> x = eq_subst \<theta> z))"
  using assms by auto

text \<open>
  The revised Lemma 5.11 (note E16 of \<^verbatim>\<open>6-3-revised.md\<close>): a Tr Etype Etype2 step can be
  decomposed into the Tr Etype Etype0 step on the same equation, with the same \<open>\<rho>''\<close>, followed
  by at most two Tr Evar Etype steps, up to one trivial equation.  The set obtained in this way is contained in the result
  of Tr Etype Etype2, and every equation of the difference is \<open>\<rho>'\<^sup>\<theta> \<overset>?= \<rho>'\<^sup>\<theta>\<close>.  The
  difference arises when the first Tr Evar Etype step maps another equation onto the second
  new equation, so that the two equations merge (\<open>Lemma_5_11_counterexample\<close> below).
\<close>

theorem Lemma_5_11:
  assumes e: "e = Upair (TEnv (Env m \<rho>)) (TEnv (Env m' \<rho>'))" and notin: "e |\<notin>| \<E>"
    and ns: "\<not> eq_solved (finsert e \<E>) e" and neq: "\<rho> \<noteq> \<rho>'" and fresh: "Inr \<rho>'' |\<notin>| V"
    and pv: "pvar \<rho>'' = pvar \<rho> |\<union>| pvar \<rho>'" and cond: "etype2_cond m \<rho> m' \<rho>'"
    and inv: "uinv (finsert e \<E>, V)"
  defines "\<theta> \<equiv> etype2_subst m \<rho> m' \<rho>' \<rho>''"
  defines "\<E>' \<equiv> eqs_subst \<theta> \<E> |\<union>| etype2_eqs m \<rho> m' \<rho>' \<rho>''"
  defines "\<E>\<^sub>1 \<equiv> \<E> |\<union>| pair_eqs m m' |\<union>|
    {|Upair (TEnv (Env fmempty \<rho>)) (TEnv (Env (bdiff m' m) \<rho>'')),
      Upair (TEnv (Env fmempty \<rho>')) (TEnv (Env (bdiff m m') \<rho>''))|}"
  obtains \<E>\<^sub>3 where "etype0 (finsert e \<E>, V) (\<E>\<^sub>1, finsert (Inr \<rho>'') V)"
    and "(evar_etype\<^sup>=\<^sup>= OO evar_etype\<^sup>=\<^sup>=) (\<E>\<^sub>1, finsert (Inr \<rho>'') V) (\<E>\<^sub>3, finsert (Inr \<rho>'') V)"
    and "\<E>\<^sub>3 |\<subseteq>| \<E>'"
    and "\<And>e'. e' |\<in>| \<E>' |-| \<E>\<^sub>3 \<Longrightarrow> e' = Upair (vimg \<theta> (Inr \<rho>')) (vimg \<theta> (Inr \<rho>'))"
proof -
  let ?B = "bdiff m m'" and ?C = "bdiff m' m" and ?P = "pair_eqs m m'"
  let ?\<sigma>2 = "esingle \<rho> (Env ?C \<rho>'')"
  let ?e\<rho> = "Upair (TEnv (Env fmempty \<rho>)) (TEnv (Env ?C \<rho>''))"
  let ?e\<rho>' = "Upair (TEnv (Env fmempty \<rho>')) (TEnv (Env ?B \<rho>''))"
  let ?V1 = "finsert (Inr \<rho>'') V"
  have vL: "valid_env (Env m \<rho>)" and vR: "valid_env (Env m' \<rho>')" and v\<E>: "valid_eqs \<E>"
    and LV: "ftv_env (Env m \<rho>) \<subseteq> fset V" and RV: "ftv_env (Env m' \<rho>') \<subseteq> fset V"
    and \<E>V: "eqs_vars \<E> \<subseteq> fset V"
    using inv e by (auto simp del: ftv_env.simps)
  have \<rho>V: "Inr \<rho> \<in> fset V" "Inr \<rho>' \<in> fset V"
    using LV RV ftv_env_iff[of "Inr \<rho>" m \<rho>] ftv_env_iff[of "Inr \<rho>'" m' \<rho>'] by blast+
  have \<rho>''\<rho>: "\<rho>'' \<noteq> \<rho>" "\<rho>'' \<noteq> \<rho>'"
    using \<rho>V fresh by auto
  have v\<theta>: "valid_subst \<theta>"
    unfolding \<theta>_def using vL vR cond neq pv by (rule valid_etype2_subst)
  have Cvalid: "valid_env (Env ?C \<rho>'')"
    using pv by (intro valid_env_bdiff[OF vR]) auto
  have c1: "pvar \<rho> |\<inter>| fmdom ?C = {||}"
    using cond by (simp add: etype2_cond_def)
  have v\<sigma>2: "valid_subst ?\<sigma>2"
    using Cvalid c1 pv by (auto simp: valid_esingle_iff)
  have C\<rho>: "Inr \<rho> \<notin> ftv C" if "fmlookup ?C z = Some C" for z C
    using cond that by (auto simp: etype2_cond_def)
  text \<open>The Tr Etype Etype0 step.\<close>
  have step0: "etype0 (finsert e \<E>, V) (\<E>\<^sub>1, ?V1)"
    unfolding \<E>\<^sub>1_def using e notin fresh pv by (intro etype0.intros) simp_all
  text \<open>The variables of \<open>\<E>\<close> and of the equations \<open>A\<^sub>i \<overset>?= A'\<^sub>i\<close> are in \<open>V\<close>, so \<open>\<rho>''\<close>
    does not occur in them.\<close>
  have PV: "eqs_vars ?P \<subseteq> fset V"
    using eqs_vars_pair_eqs[of m m' \<rho> \<rho>'] LV RV by blast
  have \<rho>''_not: "Inr \<rho>'' \<notin> eq_vars x" if "x |\<in>| \<E> |\<union>| ?P" for x
    using that \<E>V PV fresh by (auto intro: eqs_varsI)
  have e\<rho>_not: "x \<noteq> ?e\<rho>" and e\<rho>'_not: "x \<noteq> ?e\<rho>'" if "x |\<in>| \<E> |\<union>| ?P" for x
    using \<rho>''_not[OF that] by auto
  have e\<rho>_neq: "?e\<rho> \<noteq> ?e\<rho>'"
    using neq \<rho>''\<rho> by auto
  text \<open>The first Tr Evar Etype step, for \<open>\<rho>\<close>.\<close>
  define \<E>\<^sub>2 where "\<E>\<^sub>2 = finsert ?e\<rho> (eqs_subst ?\<sigma>2 (\<E>\<^sub>1 |-| {|?e\<rho>|}))"
  have e\<rho>'_in1: "?e\<rho>' |\<in>| \<E>\<^sub>1 |-| {|?e\<rho>|}"
  proof (rule fminusI)
    show "?e\<rho>' |\<in>| \<E>\<^sub>1"
      by (simp add: \<E>\<^sub>1_def)
    show "?e\<rho>' |\<notin>| {|?e\<rho>|}"
    proof
      assume "?e\<rho>' |\<in>| {|?e\<rho>|}"
      then have "?e\<rho>' = ?e\<rho>"
        by (rule fsingletonD)
      with e\<rho>_neq show False
        by metis
    qed
  qed
  have step1: "evar_etype\<^sup>=\<^sup>= (\<E>\<^sub>1, ?V1) (\<E>\<^sub>2, ?V1)"
    unfolding \<E>\<^sub>2_def
  proof (rule evar_etype_or_skip)
    show "?e\<rho> = Upair (TEnv (Env fmempty \<rho>)) (TEnv (Env ?C \<rho>''))"
      by (rule refl)
    show "?e\<rho> |\<in>| \<E>\<^sub>1"
      by (simp add: \<E>\<^sub>1_def)
    show "valid_subst ?\<sigma>2"
      by (rule v\<sigma>2)
    show "Inr \<rho> \<notin> ftv_env (Env ?C \<rho>'')"
      using \<rho>''\<rho> C\<rho> by (auto simp: ftv_env_iff)
    fix v T
    assume vT: "?e\<rho> = Upair (var_ty v) T" and nv: "v \<noteq> Inr \<rho>"
    have "var_ty v = TEnv (Env fmempty \<rho>) \<or> var_ty v = TEnv (Env ?C \<rho>'')"
      using vT by (metis Upair_inject)
    then have "v = Inr \<rho>''"
      using nv by (auto simp: var_ty_eq_TEnv)
    moreover have X: "Inr \<rho>'' \<in> eqs_vars (\<E>\<^sub>1 |-| {|?e\<rho>|})"
      using e\<rho>'_in1 by (rule eqs_varsI) simp
    ultimately show "\<not> solved_in \<E>\<^sub>1 v T"
      using X[unfolded vT] by (auto simp: solved_in_def)
  qed
  text \<open>The second Tr Evar Etype step, for \<open>\<rho>'\<close>.  Its equation is \<open>\<rho>' \<overset>?= \<rho>'\<^sup>\<theta>\<close>.\<close>
  have \<theta>\<rho>': "snd \<theta> \<rho>' = Env (fmmap (tsubst ?\<sigma>2) ?B) \<rho>''"
    by (simp add: \<theta>_def etype2_subst_apply)
  let ?e2 = "Upair (TEnv (Env fmempty \<rho>')) (TEnv (snd \<theta> \<rho>'))"
  let ?\<tau> = "esingle \<rho>' (snd \<theta> \<rho>')"
  have e2: "eq_subst ?\<sigma>2 ?e\<rho>' = ?e2"
    using neq \<rho>''\<rho> \<theta>\<rho>' by simp
  have e2_in: "?e2 |\<in>| \<E>\<^sub>2"
  proof -
    have "eq_subst ?\<sigma>2 ?e\<rho>' |\<in>| eqs_subst ?\<sigma>2 (\<E>\<^sub>1 |-| {|?e\<rho>|})"
      unfolding eqs_subst_def using e\<rho>'_in1 by (rule fimageI)
    then have "?e2 |\<in>| eqs_subst ?\<sigma>2 (\<E>\<^sub>1 |-| {|?e\<rho>|})"
      by (simp only: e2)
    then show ?thesis
      unfolding \<E>\<^sub>2_def by (rule finsertI2)
  qed
  have e2_neq: "?e2 \<noteq> ?e\<rho>"
    using neq \<rho>''\<rho> by auto
  define \<E>\<^sub>3 where "\<E>\<^sub>3 = finsert ?e2 (eqs_subst ?\<tau> (\<E>\<^sub>2 |-| {|?e2|}))"
  have v\<tau>: "valid_subst ?\<tau>"
    using valid_substD(2-4)[OF v\<theta>, of \<rho>'] by (simp add: valid_esingle_iff)
  have occ\<tau>: "Inr \<rho>' \<notin> ftv_env (snd \<theta> \<rho>')"
  proof -
    have "Inr \<rho>' \<notin> ftv (vimg \<theta> (Inr \<rho>'))"
      unfolding \<theta>_def using etype2_elim[OF cond neq \<rho>''\<rho>, of \<rho>' "Inr \<rho>'"] by simp
    then show ?thesis
      by simp
  qed
  have e\<rho>_in2: "?e\<rho> |\<in>| \<E>\<^sub>2 |-| {|?e2|}"
  proof (rule fminusI)
    show "?e\<rho> |\<in>| \<E>\<^sub>2"
      by (simp add: \<E>\<^sub>2_def)
    show "?e\<rho> |\<notin>| {|?e2|}"
    proof
      assume "?e\<rho> |\<in>| {|?e2|}"
      then have "?e\<rho> = ?e2"
        by (rule fsingletonD)
      with e2_neq show False
        by metis
    qed
  qed
  have step2: "evar_etype\<^sup>=\<^sup>= (\<E>\<^sub>2, ?V1) (\<E>\<^sub>3, ?V1)"
    unfolding \<E>\<^sub>3_def
  proof (rule evar_etype_or_skip)
    show "?e2 = Upair (TEnv (Env fmempty \<rho>')) (TEnv (snd \<theta> \<rho>'))"
      by (rule refl)
    show "?e2 |\<in>| \<E>\<^sub>2"
      by (rule e2_in)
    show "valid_subst ?\<tau>"
      by (rule v\<tau>)
    show "Inr \<rho>' \<notin> ftv_env (snd \<theta> \<rho>')"
      by (rule occ\<tau>)
    fix v T
    assume vT: "?e2 = Upair (var_ty v) T" and nv: "v \<noteq> Inr \<rho>'"
    have "var_ty v = TEnv (Env fmempty \<rho>') \<or> var_ty v = TEnv (snd \<theta> \<rho>')"
      using vT by (metis Upair_inject)
    then have "v = Inr \<rho>''"
      using nv \<theta>\<rho>' by (auto simp: var_ty_eq_TEnv)
    moreover have X: "Inr \<rho>'' \<in> eqs_vars (\<E>\<^sub>2 |-| {|?e2|})"
      using e\<rho>_in2 by (rule eqs_varsI) simp
    ultimately show "\<not> solved_in \<E>\<^sub>2 v T"
      using X[unfolded vT] by (auto simp: solved_in_def)
  qed
  have steps: "(evar_etype\<^sup>=\<^sup>= OO evar_etype\<^sup>=\<^sup>=) (\<E>\<^sub>1, ?V1) (\<E>\<^sub>3, ?V1)"
    using step1 step2 by (rule relcomppI)
  text \<open>The two substitutions compose to \<open>\<theta>\<close> (note E6).\<close>
  have C\<theta>: "fmmap (tsubst ?\<tau>) ?C = fmmap (tsubst \<theta>) ?C"
  proof (rule fmap.map_cong0)
    fix C
    assume "C \<in> fmran' ?C"
    then obtain z where z: "fmlookup ?C z = Some C"
      by (auto simp: fmlookup_ran'_iff)
    show "tsubst ?\<tau> C = tsubst \<theta> C"
    proof (rule tsubst_cong)
      show "sagree ?\<tau> \<theta> (ftv C)"
        unfolding sagree_vimg
      proof
        fix u
        assume "u \<in> ftv C"
        then have "u \<noteq> Inr \<rho>"
          using C\<rho>[OF z] by auto
        then show "vimg ?\<tau> u = vimg \<theta> u"
          unfolding \<theta>_def using neq by (cases u) (auto simp: etype2_subst_apply)
      qed
    qed
  qed
  have K1: "?\<sigma>2 \<circ>\<^sub>s ?\<tau> = \<theta>"
  proof (rule subst_eqI)
    fix v
    show "vimg (?\<sigma>2 \<circ>\<^sub>s ?\<tau>) v = vimg \<theta> v"
    proof (cases "v = Inr \<rho>")
      case True
      have "vimg (?\<sigma>2 \<circ>\<^sub>s ?\<tau>) v = TEnv (Env (fmmap (tsubst ?\<tau>) ?C) \<rho>'')"
        using True \<rho>''\<rho> by (simp add: vimg_esingle del: vimg_simps)
      also have "\<dots> = vimg \<theta> v"
        using True C\<theta> snd_etype2_subst(1)[OF cond neq, of \<rho>''] by (simp add: \<theta>_def)
      finally show ?thesis .
    next
      case False
      have "vimg (?\<sigma>2 \<circ>\<^sub>s ?\<tau>) v = vimg ?\<tau> v"
        using False by (simp add: vimg_esingle del: vimg_simps)
      also have "\<dots> = vimg \<theta> v"
        using False neq unfolding \<theta>_def
        by (simp add: vimg_esingle vimg_etype2_subst etype2_subst_apply del: vimg_simps)
      finally show ?thesis .
    qed
  qed
  have e\<rho>\<tau>: "eq_subst ?\<tau> ?e\<rho> = Upair (var_ty (Inr \<rho>)) (vimg \<theta> (Inr \<rho>))"
  proof -
    have "eq_subst ?\<tau> ?e\<rho> = Upair (tsubst ?\<tau> (var_ty (Inr \<rho>))) (tsubst ?\<tau> (vimg ?\<sigma>2 (Inr \<rho>)))"
      by (simp add: vimg_esingle del: tsubst_var_ty)
    also have "\<dots> = Upair (var_ty (Inr \<rho>)) (vimg (?\<sigma>2 \<circ>\<^sub>s ?\<tau>) (Inr \<rho>))"
      using neq by (simp add: vimg_esingle del: vimg_simps)
    finally show ?thesis
      by (simp only: K1)
  qed
  have \<E>': "\<E>' = eqs_subst \<theta> \<E> |\<union>| eqs_subst \<theta> ?P |\<union>|
      {|Upair (var_ty (Inr \<rho>)) (vimg \<theta> (Inr \<rho>)), Upair (var_ty (Inr \<rho>')) (vimg \<theta> (Inr \<rho>'))|}"
    unfolding \<E>'_def \<theta>_def by (simp add: etype2_eqs_vimg[OF cond neq])
  have e2v: "?e2 = Upair (var_ty (Inr \<rho>')) (vimg \<theta> (Inr \<rho>'))"
    by simp
  text \<open>The equations of \<open>\<E>\<^sub>3\<close>.  The large equations stay folded in the following
    steps: the simplifier would unfold them into case distinctions.\<close>
  have c: "eq_subst ?\<tau> (eq_subst ?\<sigma>2 z) = eq_subst \<theta> z" for z
    by (cases z) (simp add: tsubst_scomp[symmetric] K1)
  have \<E>\<^sub>1m: "z |\<in>| \<E>\<^sub>1 \<and> z \<noteq> ?e\<rho> \<longleftrightarrow> z = ?e\<rho>' \<or> z |\<in>| \<E> |\<union>| ?P" for z
  proof
    assume "z |\<in>| \<E>\<^sub>1 \<and> z \<noteq> ?e\<rho>"
    then show "z = ?e\<rho>' \<or> z |\<in>| \<E> |\<union>| ?P"
      unfolding \<E>\<^sub>1_def by auto
  next
    assume "z = ?e\<rho>' \<or> z |\<in>| \<E> |\<union>| ?P"
    then show "z |\<in>| \<E>\<^sub>1 \<and> z \<noteq> ?e\<rho>"
    proof
      assume "z = ?e\<rho>'"
      then show ?thesis
        using e\<rho>'_in1 by simp
    next
      assume z: "z |\<in>| \<E> |\<union>| ?P"
      then have "z |\<in>| \<E>\<^sub>1"
        unfolding \<E>\<^sub>1_def by simp
      then show ?thesis
        using e\<rho>_not[OF z] by simp
    qed
  qed
  have in3: "x |\<in>| \<E>\<^sub>3 \<longleftrightarrow> x = ?e2 \<or> x = eq_subst ?\<tau> ?e\<rho> \<or>
      (\<exists>y. y |\<in>| \<E> |\<union>| ?P \<and> eq_subst ?\<sigma>2 y \<noteq> ?e2 \<and> x = eq_subst \<theta> y)" for x
  proof -
    have "x |\<in>| \<E>\<^sub>3 \<longleftrightarrow> x = ?e2 \<or> (\<exists>y. (y |\<in>| \<E>\<^sub>2 \<and> y \<noteq> ?e2) \<and> x = eq_subst ?\<tau> y)"
      unfolding \<E>\<^sub>3_def by (rule fmember_finsert_eqs_subst)
    also have "\<dots> \<longleftrightarrow> x = ?e2 \<or> (\<exists>y. ((y = ?e\<rho> \<or>
        (\<exists>z. (z = ?e\<rho>' \<or> z |\<in>| \<E> |\<union>| ?P) \<and> y = eq_subst ?\<sigma>2 z)) \<and> y \<noteq> ?e2) \<and>
        x = eq_subst ?\<tau> y)"
      unfolding \<E>\<^sub>2_def fmember_finsert_eqs_subst \<E>\<^sub>1m by (rule refl)
    also have "\<dots> \<longleftrightarrow> x = ?e2 \<or> x = eq_subst ?\<tau> ?e\<rho> \<or>
        (\<exists>y. y |\<in>| \<E> |\<union>| ?P \<and> eq_subst ?\<sigma>2 y \<noteq> ?e2 \<and> x = eq_subst \<theta> y)"
      using e2_neq e2 c by (rule members_two_steps)
    finally show ?thesis .
  qed
  show ?thesis
  proof (rule that)
    show "etype0 (finsert e \<E>, V) (\<E>\<^sub>1, ?V1)"
      by (rule step0)
    show "(evar_etype\<^sup>=\<^sup>= OO evar_etype\<^sup>=\<^sup>=) (\<E>\<^sub>1, ?V1) (\<E>\<^sub>3, ?V1)"
      by (rule steps)
    show "\<E>\<^sub>3 |\<subseteq>| \<E>'"
    proof
      fix x
      assume x: "x |\<in>| \<E>\<^sub>3"
      show "x |\<in>| \<E>'"
      proof (cases "x = ?e2 \<or> x = eq_subst ?\<tau> ?e\<rho>")
        case True
        then have "x = Upair (var_ty (Inr \<rho>')) (vimg \<theta> (Inr \<rho>')) \<or>
            x = Upair (var_ty (Inr \<rho>)) (vimg \<theta> (Inr \<rho>))"
          unfolding e\<rho>\<tau> e2v .
        then show ?thesis
          unfolding \<E>' by auto
      next
        case False
        then obtain y where "y |\<in>| \<E> |\<union>| ?P" and "x = eq_subst \<theta> y"
          using x unfolding in3 by blast
        then show ?thesis
          unfolding \<E>' by (auto simp: fmember_eqs_subst)
      qed
    qed
    fix e'
    assume e': "e' |\<in>| \<E>' |-| \<E>\<^sub>3"
    then have e'1: "e' |\<in>| \<E>'" and e'3: "e' |\<notin>| \<E>\<^sub>3"
      by simp_all
    have ne2: "e' \<noteq> ?e2" and ne\<rho>: "e' \<noteq> eq_subst ?\<tau> ?e\<rho>"
      and nex: "\<not> (\<exists>y. y |\<in>| \<E> |\<union>| ?P \<and> eq_subst ?\<sigma>2 y \<noteq> ?e2 \<and> e' = eq_subst \<theta> y)"
      using e'3 unfolding in3 by blast+
    have "e' \<noteq> Upair (var_ty (Inr \<rho>')) (vimg \<theta> (Inr \<rho>'))"
      using ne2 unfolding e2v .
    moreover have "e' \<noteq> Upair (var_ty (Inr \<rho>)) (vimg \<theta> (Inr \<rho>))"
      using ne\<rho> unfolding e\<rho>\<tau> .
    ultimately have "e' |\<in>| eqs_subst \<theta> \<E> |\<union>| eqs_subst \<theta> ?P"
      using e'1 unfolding \<E>' by auto
    then obtain y where y: "y |\<in>| \<E> |\<union>| ?P" and e'y: "e' = eq_subst \<theta> y"
      by (auto simp: fmember_eqs_subst)
    have \<sigma>y: "eq_subst ?\<sigma>2 y = ?e2"
      using nex y e'y by blast
    have "e' = eq_subst ?\<tau> (eq_subst ?\<sigma>2 y)"
      by (simp only: e'y c)
    also have "\<dots> = eq_subst ?\<tau> ?e2"
      by (simp only: \<sigma>y)
    also have "\<dots> = Upair (vimg \<theta> (Inr \<rho>')) (vimg \<theta> (Inr \<rho>'))"
    proof -
      have "tsubst ?\<tau> (TEnv (snd \<theta> \<rho>')) = TEnv (snd \<theta> \<rho>')"
        using occ\<tau> by (intro tsubst_esingle_idle) simp
      then show ?thesis
        by simp
    qed
    finally show "e' = Upair (vimg \<theta> (Inr \<rho>')) (vimg \<theta> (Inr \<rho>'))" .
  qed
qed

text \<open>
  The counterexample to the literal Lemma 5.11: \<open>\<E> = {\<rho> \<overset>?= \<rho>'}\<close> and the displayed equation
  \<open>{x:\<alpha>}\<rho> \<overset>?= {x:\<beta>}\<rho>'\<close>, with \<open>x\<close>, \<open>\<alpha>\<close>, \<open>\<beta>\<close> the variables \<open>0\<close>, \<open>0\<close>, \<open>1\<close>.  Tr Etype Etype2
  yields \<open>{\<rho>'' \<overset>?= \<rho>'', \<alpha> \<overset>?= \<beta>, \<rho> \<overset>?= \<rho>'', \<rho>' \<overset>?= \<rho>''}\<close>, but no Tr Etype Etype0 step followed
  by Tr Evar Etype steps yields this set.  Tr Etype Etype0 applied to this set produces no
  equation \<open>\<rho>\<^sub>1 \<overset>?= \<rho>\<^sub>1\<close>: its new equations are \<open>\<alpha> \<overset>?= \<beta>\<close> and two equations with different
  sides.  Tr Evar Etype never produces such an equation from a set without one
  (\<open>evar_etype_no_triv\<close>).
\<close>

definition no_triv_evar :: "teqs \<Rightarrow> bool" where
  "no_triv_evar \<E> \<longleftrightarrow> (\<forall>\<sigma>. Upair (TEnv (Env fmempty \<sigma>)) (TEnv (Env fmempty \<sigma>)) |\<notin>| \<E>)"

lemma fmmap_eq_fmempty_iff: "fmmap f m = fmempty \<longleftrightarrow> m = fmempty"
proof
  assume "fmmap f m = fmempty"
  then have "fmdom m = {||}"
    by (metis fmdom_empty fmdom_map)
  then show "m = fmempty"
    by (metis fmrestrict_fset_dom fmrestrict_fset_null)
qed simp

lemma fmadd_eq_fmempty_iff: "m ++\<^sub>f m' = fmempty \<longleftrightarrow> m = fmempty \<and> m' = fmempty"
proof
  assume "m ++\<^sub>f m' = fmempty"
  then have "fmdom m |\<union>| fmdom m' = {||}"
    by (metis fmdom_add fmdom_empty)
  then have "fmdom m = {||}" and "fmdom m' = {||}"
    by simp_all
  then show "m = fmempty \<and> m' = fmempty"
    by (metis fmrestrict_fset_dom fmrestrict_fset_null)
qed simp

lemma tsubst_esingle_evar:
  assumes "tsubst (esingle \<rho>1 E1) X = TEnv (Env fmempty \<sigma>)"
  shows "X = TEnv (Env fmempty \<sigma>) \<or> (X = TEnv (Env fmempty \<rho>1) \<and> E1 = Env fmempty \<sigma>)"
proof (cases X)
  case (TEnv F)
  obtain n \<rho>2 where F: "F = Env n \<rho>2"
    by (cases F)
  show ?thesis
  proof (cases "\<rho>2 = \<rho>1")
    case True
    then have "fmmap (tsubst (esingle \<rho>1 E1)) n ++\<^sub>f ebinds E1 = fmempty" and "erow E1 = \<sigma>"
      using assms TEnv F by simp_all
    then have "n = fmempty" and "ebinds E1 = fmempty"
      by (simp_all add: fmadd_eq_fmempty_iff fmmap_eq_fmempty_iff)
    then show ?thesis
      using TEnv F True \<open>erow E1 = \<sigma>\<close> Env_ebinds_erow[of E1] by auto
  next
    case False
    then show ?thesis
      using assms TEnv F by (simp add: fmmap_eq_fmempty_iff)
  qed
qed (use assms in simp_all)

lemma evar_etype_no_triv:
  assumes "evar_etype S S'" and "no_triv_evar (fst S)"
  shows "no_triv_evar (fst S')"
  using assms(1)
proof cases
  case (1 e \<rho> E \<E> V)
  show ?thesis
    unfolding no_triv_evar_def
  proof (intro allI)
    fix \<sigma>
    let ?t = "Upair (TEnv (Env fmempty \<sigma>)) (TEnv (Env fmempty \<sigma>))"
    show "?t |\<notin>| fst S'"
    proof
      assume "?t |\<in>| fst S'"
      then have "?t = e \<or> ?t |\<in>| eqs_subst (esingle \<rho> E) \<E>"
        using 1 by simp
      then show False
      proof
        assume "?t = e"
        then have "E = Env fmempty \<sigma>" and "\<rho> = \<sigma>"
          using 1 by auto
        then show False
          using 1 by simp
      next
        assume "?t |\<in>| eqs_subst (esingle \<rho> E) \<E>"
        then obtain x where x: "x |\<in>| \<E>" and tx: "?t = eq_subst (esingle \<rho> E) x"
          by (auto simp: fmember_eqs_subst)
        obtain X Y where xXY: "x = Upair X Y"
          by (cases x)
        have "tsubst (esingle \<rho> E) X = TEnv (Env fmempty \<sigma>)" and "tsubst (esingle \<rho> E) Y = TEnv (Env fmempty \<sigma>)"
          using tx xXY by auto
        then have X: "X = TEnv (Env fmempty \<sigma>) \<or> (X = TEnv (Env fmempty \<rho>) \<and> E = Env fmempty \<sigma>)"
          and Y: "Y = TEnv (Env fmempty \<sigma>) \<or> (Y = TEnv (Env fmempty \<rho>) \<and> E = Env fmempty \<sigma>)"
          by (simp_all add: tsubst_esingle_evar)
        have triv: "Upair (TEnv (Env fmempty \<sigma>')) (TEnv (Env fmempty \<sigma>')) |\<notin>| \<E>" for \<sigma>'
          using assms(2) 1 by (auto simp: no_triv_evar_def)
        show False
        proof (cases "X = Y")
          case True
          then show False
            using X x xXY triv by auto
        next
          case False
          then have "x = Upair (TEnv (Env fmempty \<rho>)) (TEnv E)"
            using X Y xXY by auto
          then show False
            using x 1 by simp
        qed
      qed
    qed
  qed
qed

lemma evar_etype_steps_no_triv:
  "evar_etype\<^sup>*\<^sup>* S S' \<Longrightarrow> no_triv_evar (fst S) \<Longrightarrow> no_triv_evar (fst S')"
  by (induction rule: rtranclp_induct) (auto dest: evar_etype_no_triv)

lemma Lemma_5_11_counterexample:
  defines "\<rho> \<equiv> EVar {|0|} 0" and "\<rho>' \<equiv> EVar {|0|} 1" and "\<rho>'' \<equiv> EVar {|0|} 2"
  defines "e \<equiv> Upair (TEnv (\<lbrace>0 : TVar 0\<rbrace> (Env fmempty \<rho>))) (TEnv (\<lbrace>0 : TVar 1\<rbrace> (Env fmempty \<rho>')))"
    and "\<E> \<equiv> {|Upair (TEnv (Env fmempty \<rho>)) (TEnv (Env fmempty \<rho>'))|}"
    and "V \<equiv> {|Inl 0, Inl 1, Inr \<rho>, Inr \<rho>'|}"
    and "\<E>' \<equiv> {|Upair (TEnv (Env fmempty \<rho>'')) (TEnv (Env fmempty \<rho>'')), Upair (TVar 0) (TVar 1),
      Upair (TEnv (Env fmempty \<rho>)) (TEnv (Env fmempty \<rho>'')),
      Upair (TEnv (Env fmempty \<rho>')) (TEnv (Env fmempty \<rho>''))|}"
  shows "uinv (finsert e \<E>, V)" and "(finsert e \<E>, V) \<Rrightarrow>\<^sub>u (\<E>', finsert (Inr \<rho>'') V)"
    and "\<not> (\<exists>S\<^sub>1. etype0 (finsert e \<E>, V) S\<^sub>1 \<and> evar_etype\<^sup>*\<^sup>* S\<^sub>1 (\<E>', finsert (Inr \<rho>'') V))"
proof -
  let ?m = "fmupd 0 (TVar 0) fmempty :: (var, ty) fmap" and ?m' = "fmupd 0 (TVar 1) fmempty :: (var, ty) fmap"
  have neq: "\<rho> \<noteq> \<rho>'" "\<rho>'' \<noteq> \<rho>" "\<rho>'' \<noteq> \<rho>'"
    by (simp_all add: \<rho>_def \<rho>'_def \<rho>''_def)
  have p: "pvar \<rho> = {|0|}" "pvar \<rho>' = {|0|}" "pvar \<rho>'' = {|0|}"
    by (simp_all add: \<rho>_def \<rho>'_def \<rho>''_def)
  have e: "e = Upair (TEnv (Env ?m \<rho>)) (TEnv (Env ?m' \<rho>'))"
    by (simp add: e_def)
  show "uinv (finsert e \<E>, V)"
    by (simp add: e \<E>_def V_def p fmran_fmupd_new)
  have bd: "bdiff ?m ?m' = fmempty" "bdiff ?m' ?m = fmempty"
    by (simp_all add: bdiff_def)
  have pe: "pair_eqs ?m ?m' = {|Upair (TVar 0) (TVar 1)|}"
    by (simp add: pair_eqs_def)
  have cond: "etype2_cond ?m \<rho> ?m' \<rho>'"
    by (simp add: etype2_cond_def bdiff_def)
  have ne: "e |\<notin>| \<E>"
    using neq by (auto simp: e \<E>_def)
  have ns: "\<not> eq_solved (finsert e \<E>) e"
  proof
    assume "eq_solved (finsert e \<E>) e"
    then obtain v T where "e = Upair (var_ty v) T"
      by (auto simp: eq_solved_def)
    then have "var_ty v = TEnv (Env ?m \<rho>) \<or> var_ty v = TEnv (Env ?m' \<rho>')"
      by (auto simp: e)
    then show False
      by (cases v) auto
  qed
  have "(finsert e \<E>, V) \<Rrightarrow>\<^sub>u (eqs_subst (etype2_subst ?m \<rho> ?m' \<rho>' \<rho>'') \<E> |\<union>|
      etype2_eqs ?m \<rho> ?m' \<rho>' \<rho>'', finsert (Inr \<rho>'') V)"
    using e ne ns neq cond by (intro utr.EtypeEtype2) (auto simp: V_def p)
  moreover have "eqs_subst (etype2_subst ?m \<rho> ?m' \<rho>' \<rho>'') \<E> |\<union>| etype2_eqs ?m \<rho> ?m' \<rho>' \<rho>'' = \<E>'"
    unfolding etype2_eqs_def bd pe using neq
    by (auto simp: etype2_subst_apply \<E>_def \<E>'_def bdiff_def)
  ultimately show "(finsert e \<E>, V) \<Rrightarrow>\<^sub>u (\<E>', finsert (Inr \<rho>'') V)"
    by simp
  show "\<not> (\<exists>S\<^sub>1. etype0 (finsert e \<E>, V) S\<^sub>1 \<and> evar_etype\<^sup>*\<^sup>* S\<^sub>1 (\<E>', finsert (Inr \<rho>'') V))"
  proof
    assume "\<exists>S\<^sub>1. etype0 (finsert e \<E>, V) S\<^sub>1 \<and> evar_etype\<^sup>*\<^sup>* S\<^sub>1 (\<E>', finsert (Inr \<rho>'') V)"
    then obtain S\<^sub>1 where s0: "etype0 (finsert e \<E>, V) S\<^sub>1" and s: "evar_etype\<^sup>*\<^sup>* S\<^sub>1 (\<E>', finsert (Inr \<rho>'') V)"
      by blast
    have "no_triv_evar (fst S\<^sub>1)"
      using s0
    proof cases
      case (1 e0 m0 \<rho>a m0' \<rho>b \<E>0 \<rho>x)
      have e0: "e0 |\<in>| finsert e \<E>"
        using 1 by (metis finsertI1)
      have \<E>0: "\<E>0 |\<subseteq>| finsert e \<E>"
        using 1 by auto
      have \<rho>x: "\<rho>x \<noteq> \<rho>a" "\<rho>x \<noteq> \<rho>b"
      proof -
        have "Inr \<rho>a \<in> eq_vars e0" and "Inr \<rho>b \<in> eq_vars e0"
          using 1 by simp_all
        moreover have "eq_vars e0 \<subseteq> fset V"
          using e0 by (auto simp: e \<E>_def V_def fmran_fmupd_new)
        ultimately show "\<rho>x \<noteq> \<rho>a" "\<rho>x \<noteq> \<rho>b"
          using 1 by auto
      qed
      have P: "pair_eqs m0 m0' |\<subseteq>| {|Upair (TVar 0) (TVar 1)|}"
      proof -
        have "e0 = e \<or> e0 = Upair (TEnv (Env fmempty \<rho>)) (TEnv (Env fmempty \<rho>'))"
          using e0 by (simp add: \<E>_def)
        then have "(m0 = ?m \<and> m0' = ?m') \<or> (m0 = ?m' \<and> m0' = ?m) \<or> (m0 = fmempty \<and> m0' = fmempty)"
          using 1 by (auto simp: e)
        then show ?thesis
          by (auto simp: pair_eqs_def Upair_commute)
      qed
      show ?thesis
        unfolding no_triv_evar_def
      proof
        fix \<sigma>
        have "Upair (TEnv (Env fmempty \<sigma>)) (TEnv (Env fmempty \<sigma>)) |\<notin>| finsert e \<E>"
          using neq by (auto simp: e \<E>_def)
        moreover have "Upair (TEnv (Env fmempty \<sigma>)) (TEnv (Env fmempty \<sigma>)) |\<notin>| pair_eqs m0 m0'"
          using P by auto
        moreover have "Upair (TEnv (Env fmempty \<sigma>)) (TEnv (Env fmempty \<sigma>)) \<noteq>
            Upair (TEnv (Env fmempty \<rho>a)) (TEnv (Env (bdiff m0' m0) \<rho>x))"
          and "Upair (TEnv (Env fmempty \<sigma>)) (TEnv (Env fmempty \<sigma>)) \<noteq>
            Upair (TEnv (Env fmempty \<rho>b)) (TEnv (Env (bdiff m0 m0') \<rho>x))"
          using \<rho>x by auto
        ultimately show "Upair (TEnv (Env fmempty \<sigma>)) (TEnv (Env fmempty \<sigma>)) |\<notin>| fst S\<^sub>1"
          using 1 \<E>0 by auto
      qed
    qed
    then have "no_triv_evar \<E>'"
      using evar_etype_steps_no_triv[OF s] by simp
    then have "Upair (TEnv (Env fmempty \<rho>'')) (TEnv (Env fmempty \<rho>'')) |\<notin>| \<E>'"
      unfolding no_triv_evar_def by blast
    then show False
      by (simp add: \<E>'_def)
  qed
qed

subsection \<open>The coalesce rules\<close>

text \<open>Tr Tvar Tvar Coalesce and Tr Evar Evar Coalesce are special instances of Tr Tvar Type and
  Tr Evar Etype: an equation between two variables that both occur elsewhere is not solved.\<close>

lemma not_eq_solved_elsewhere:
  assumes "e |\<notin>| \<E>" and "\<And>v T. e = Upair (var_ty v) T \<Longrightarrow> v \<in> eqs_vars \<E>"
  shows "\<not> eq_solved (finsert e \<E>) e"
proof
  assume "eq_solved (finsert e \<E>) e"
  then obtain v T where e: "e = Upair (var_ty v) T" and s: "solved_in (finsert e \<E>) v T"
    by (auto simp: eq_solved_def)
  have "v \<notin> eqs_vars (finsert e \<E> |-| {|e|})"
    using s e by (simp add: solved_in_def)
  moreover have "finsert e \<E> |-| {|e|} = \<E>"
    using assms(1) by auto
  ultimately show False
    using assms(2)[OF e] by simp
qed

lemma Tr_Tvar_Tvar_Coalesce:
  assumes "e = Upair (TVar \<alpha>) (TVar \<beta>)" and "e |\<notin>| \<E>"
    and "Inl \<alpha> \<in> eqs_vars \<E>" and "Inl \<beta> \<in> eqs_vars \<E>" and "\<alpha> \<noteq> \<beta>"
  shows "(finsert e \<E>, V) \<Rrightarrow>\<^sub>u (finsert e (eqs_subst (tsingle \<alpha> (TVar \<beta>)) \<E>), V)"
proof (rule utr.TvarType[OF assms(1,2)])
  show "\<not> eq_solved (finsert e \<E>) e"
  proof (rule not_eq_solved_elsewhere[OF assms(2)])
    fix v T
    assume "e = Upair (var_ty v) T"
    then have "var_ty v = TVar \<alpha> \<or> var_ty v = TVar \<beta>"
      using assms(1) by auto
    then have "v = Inl \<alpha> \<or> v = Inl \<beta>"
      by (cases v) auto
    then show "v \<in> eqs_vars \<E>"
      using assms(3,4) by blast
  qed
  show "Inl \<alpha> \<notin> ftv (TVar \<beta>)"
    using assms(5) by simp
qed

lemma Tr_Evar_Evar_Coalesce:
  assumes "e = Upair (TEnv (Env fmempty \<rho>)) (TEnv (Env fmempty \<rho>'))" and "e |\<notin>| \<E>"
    and "Inr \<rho> \<in> eqs_vars \<E>" and "Inr \<rho>' \<in> eqs_vars \<E>" and "\<rho> \<noteq> \<rho>'" and "pvar \<rho> |\<subseteq>| pvar \<rho>'"
  shows "(finsert e \<E>, V) \<Rrightarrow>\<^sub>u (finsert e (eqs_subst (esingle \<rho> (Env fmempty \<rho>')) \<E>), V)"
proof (rule utr.EvarEtype[OF assms(1,2)])
  show "\<not> eq_solved (finsert e \<E>) e"
  proof (rule not_eq_solved_elsewhere[OF assms(2)])
    fix v T
    assume "e = Upair (var_ty v) T"
    then have "var_ty v = TEnv (Env fmempty \<rho>) \<or> var_ty v = TEnv (Env fmempty \<rho>')"
      using assms(1) by auto
    then have "v = Inr \<rho> \<or> v = Inr \<rho>'"
      by (cases v) auto
    then show "v \<in> eqs_vars \<E>"
      using assms(3,4) by blast
  qed
  show "valid_subst (esingle \<rho> (Env fmempty \<rho>'))"
    using assms(6) by (simp add: valid_esingle_iff)
  show "Inr \<rho> \<notin> ftv_env (Env fmempty \<rho>')"
    using assms(5) by simp
qed

subsection \<open>The example before Lemma 5.19\<close>

lemma fset_fmran_fmupd_fresh [simp]:
  "fmlookup m x = None \<Longrightarrow> fset (fmran (fmupd x A m)) = insert A (fset (fmran m))"
  by (rule fmran_fmupd_new)

text \<open>
  \<open>\<U>(\<E>\<^sub>1) \<subseteq> \<U>(\<E>\<^sub>2)\<close> fails for a step of Tr Etype Etype2, because of the fresh variable
  \<open>\<rho>''\<close>.  Tr Etype Etype0 gives the same set here, and it is already solved (note E6: the
  remark of the original that Tr Etype Etype0 solves no variable is false).  Here \<open>x, y, z\<close> are the variables \<open>0, 1, 2\<close>, \<open>\<alpha>, \<beta>, \<gamma>\<close> the type variables \<open>0, 1, 2\<close>,
  and \<open>\<rho>\<^sub>{\<^sub>x\<^sub>}\<close>, \<open>\<rho>'\<^sub>{\<^sub>y\<^sub>}\<close>, \<open>\<rho>''\<^sub>{\<^sub>x\<^sub>,\<^sub>y\<^sub>}\<close>, \<open>\<rho>'''\<^sub>{\<^sub>x\<^sub>,\<^sub>y\<^sub>,\<^sub>z\<^sub>}\<close> environment type variables with the
  indicated prohibited variables.
\<close>

lemma example_before_Lemma_5_19:
  defines "\<rho> \<equiv> EVar {|0|} 0" and "\<rho>' \<equiv> EVar {|1|} 0" and "\<rho>'' \<equiv> EVar {|0, 1|} 0"
    and "\<rho>''' \<equiv> EVar {|0, 1, 2|} 0"
  defines "\<E>\<^sub>1 \<equiv> {|Upair (TEnv (\<lbrace>0 : TVar 0\<rbrace> (Env fmempty \<rho>))) (TEnv (\<lbrace>1 : TVar 1\<rbrace> (Env fmempty \<rho>')))|}"
    and "\<E>\<^sub>2 \<equiv> {|Upair (TEnv (Env fmempty \<rho>)) (TEnv (\<lbrace>1 : TVar 1\<rbrace> (Env fmempty \<rho>''))),
      Upair (TEnv (Env fmempty \<rho>')) (TEnv (\<lbrace>0 : TVar 0\<rbrace> (Env fmempty \<rho>'')))|}"
    and "V\<^sub>1 \<equiv> {|Inl 0, Inl 1, Inr \<rho>, Inr \<rho>'|}"
    and "\<theta>\<^sub>1 \<equiv> (TVar, (\<lambda>\<sigma>. Env fmempty \<sigma>)
      (\<rho> := \<lbrace>1 : TVar 1\<rbrace> (\<lbrace>2 : TVar 2 \<rightarrow> TVar 2\<rbrace> (Env fmempty \<rho>''')),
       \<rho>' := \<lbrace>0 : TVar 0\<rbrace> (\<lbrace>2 : TVar 2 \<rightarrow> TVar 2\<rbrace> (Env fmempty \<rho>''')),
       \<rho>'' := \<lbrace>2 : TVar 2\<rbrace> (Env fmempty \<rho>''')))"
  shows "uinv (\<E>\<^sub>1, V\<^sub>1)" and "(\<E>\<^sub>1, V\<^sub>1) \<Rrightarrow>\<^sub>u (\<E>\<^sub>2, finsert (Inr \<rho>'') V\<^sub>1)"
    and "unifier \<theta>\<^sub>1 \<E>\<^sub>1" and "\<not> unifier \<theta>\<^sub>1 \<E>\<^sub>2"
    and "etype0 (\<E>\<^sub>1, V\<^sub>1) (\<E>\<^sub>2, finsert (Inr \<rho>'') V\<^sub>1)" and "solved \<E>\<^sub>2"
proof -
  let ?m = "fmupd 0 (TVar 0) fmempty :: (var, ty) fmap" and ?m' = "fmupd 1 (TVar 1) fmempty :: (var, ty) fmap"
  have p: "pvar \<rho> = {|0|}" "pvar \<rho>' = {|1|}" "pvar \<rho>'' = {|0, 1|}" "pvar \<rho>''' = {|0, 1, 2|}"
    by (simp_all add: \<rho>_def \<rho>'_def \<rho>''_def \<rho>'''_def)
  have evar_neqI: "\<sigma> \<noteq> \<sigma>'" if "x |\<in>| pvar \<sigma>" and "x |\<notin>| pvar \<sigma>'" for x \<sigma> \<sigma>'
    using that by auto
  have neq: "\<rho> \<noteq> \<rho>'" "\<rho>'' \<noteq> \<rho>" "\<rho>'' \<noteq> \<rho>'" "\<rho>''' \<noteq> \<rho>" "\<rho>''' \<noteq> \<rho>'" "\<rho>''' \<noteq> \<rho>''"
  proof -
    show "\<rho> \<noteq> \<rho>'"
      by (rule evar_neqI[of 0]) (simp_all add: p)
    show "\<rho>'' \<noteq> \<rho>"
      by (rule evar_neqI[of 1]) (simp_all add: p)
    show "\<rho>'' \<noteq> \<rho>'"
      by (rule evar_neqI[of 0]) (simp_all add: p)
    show "\<rho>''' \<noteq> \<rho>"
      by (rule evar_neqI[of 1]) (simp_all add: p)
    show "\<rho>''' \<noteq> \<rho>'"
      by (rule evar_neqI[of 0]) (simp_all add: p)
    show "\<rho>''' \<noteq> \<rho>''"
      by (rule evar_neqI[of 2]) (simp_all add: p)
  qed
  have e: "\<E>\<^sub>1 = finsert (Upair (TEnv (Env ?m \<rho>)) (TEnv (Env ?m' \<rho>'))) {||}"
    by (simp add: \<E>\<^sub>1_def)
  show "uinv (\<E>\<^sub>1, V\<^sub>1)"
    by (simp add: \<E>\<^sub>1_def V\<^sub>1_def p)
  have bd: "bdiff ?m ?m' = ?m" "bdiff ?m' ?m = ?m'"
    by (simp_all add: bdiff_def)
  have pe: "pair_eqs ?m ?m' = {||}"
    by (simp add: pair_eqs_def)
  have cond: "etype2_cond ?m \<rho> ?m' \<rho>'"
    by (simp add: etype2_cond_def bd p fmlookup_bdiff)
  have ns: "\<not> eq_solved (finsert (Upair (TEnv (Env ?m \<rho>)) (TEnv (Env ?m' \<rho>'))) {||})
      (Upair (TEnv (Env ?m \<rho>)) (TEnv (Env ?m' \<rho>')))"
  proof
    assume "eq_solved (finsert (Upair (TEnv (Env ?m \<rho>)) (TEnv (Env ?m' \<rho>'))) {||})
      (Upair (TEnv (Env ?m \<rho>)) (TEnv (Env ?m' \<rho>')))"
    then obtain v T where "Upair (TEnv (Env ?m \<rho>)) (TEnv (Env ?m' \<rho>')) = Upair (var_ty v) T"
      by (auto simp: eq_solved_def)
    then have "var_ty v = TEnv (Env ?m \<rho>) \<or> var_ty v = TEnv (Env ?m' \<rho>')"
      by auto
    then show False
      by (cases v) auto
  qed
  have "(\<E>\<^sub>1, V\<^sub>1) \<Rrightarrow>\<^sub>u (eqs_subst (etype2_subst ?m \<rho> ?m' \<rho>' \<rho>'') {||} |\<union>|
      etype2_eqs ?m \<rho> ?m' \<rho>' \<rho>'', finsert (Inr \<rho>'') V\<^sub>1)"
    unfolding e using ns neq cond
    by (intro utr.EtypeEtype2) (auto simp: V\<^sub>1_def p)
  moreover have "eqs_subst (etype2_subst ?m \<rho> ?m' \<rho>' \<rho>'') {||} |\<union>| etype2_eqs ?m \<rho> ?m' \<rho>' \<rho>'' = \<E>\<^sub>2"
    unfolding etype2_eqs_def bd pe by (simp add: etype2_subst_apply \<E>\<^sub>2_def fmmap_fmupd)
  ultimately show "(\<E>\<^sub>1, V\<^sub>1) \<Rrightarrow>\<^sub>u (\<E>\<^sub>2, finsert (Inr \<rho>'') V\<^sub>1)"
    by simp
  have v: "valid_subst \<theta>\<^sub>1"
  proof -
    have 1: "valid_ty (fst \<theta>\<^sub>1 \<alpha>)" for \<alpha>
      by (simp add: \<theta>\<^sub>1_def)
    have 2: "valid_env (snd \<theta>\<^sub>1 \<sigma>) \<and> edom (snd \<theta>\<^sub>1 \<sigma>) |\<inter>| pvar \<sigma> = {||} \<and>
        pvar \<sigma> |\<subseteq>| pvar (erow (snd \<theta>\<^sub>1 \<sigma>))" for \<sigma>
      using neq by (auto simp: \<theta>\<^sub>1_def p)
    have "sdom \<theta>\<^sub>1 \<subseteq> {Inr \<rho>, Inr \<rho>', Inr \<rho>''}"
      by (auto simp: sdom_def \<theta>\<^sub>1_def split: if_splits)
    then have 3: "finite (sdom \<theta>\<^sub>1)"
      by (rule finite_subset) simp
    show ?thesis
      using 1 2 3 by (simp add: valid_subst_def del: valid_env_iff)
  qed
  have "tsubst \<theta>\<^sub>1 (TEnv (Env ?m \<rho>)) = tsubst \<theta>\<^sub>1 (TEnv (Env ?m' \<rho>'))"
    using neq by (auto simp: \<theta>\<^sub>1_def fmmap_fmupd intro!: fmap_ext)
  then show "unifier \<theta>\<^sub>1 \<E>\<^sub>1"
    using v by (simp add: e)
  have "tsubst \<theta>\<^sub>1 (TEnv (Env fmempty \<rho>)) \<noteq> tsubst \<theta>\<^sub>1 (TEnv (\<lbrace>1 : TVar 1\<rbrace> (Env fmempty \<rho>'')))"
  proof
    assume "tsubst \<theta>\<^sub>1 (TEnv (Env fmempty \<rho>)) = tsubst \<theta>\<^sub>1 (TEnv (\<lbrace>1 : TVar 1\<rbrace> (Env fmempty \<rho>'')))"
    then have "elookup (esubst \<theta>\<^sub>1 (Env fmempty \<rho>)) 2 = elookup (esubst \<theta>\<^sub>1 (\<lbrace>1 : TVar 1\<rbrace> (Env fmempty \<rho>''))) 2"
      by simp
    then show False
      using neq by (simp add: \<theta>\<^sub>1_def fmmap_fmupd)
  qed
  then show "\<not> unifier \<theta>\<^sub>1 \<E>\<^sub>2"
    by (simp add: \<E>\<^sub>2_def)
  have "etype0 (finsert (Upair (TEnv (Env ?m \<rho>)) (TEnv (Env ?m' \<rho>'))) {||}, V\<^sub>1)
      ({||} |\<union>| pair_eqs ?m ?m' |\<union>|
        {|Upair (TEnv (Env fmempty \<rho>)) (TEnv (Env (bdiff ?m' ?m) \<rho>'')),
          Upair (TEnv (Env fmempty \<rho>')) (TEnv (Env (bdiff ?m ?m') \<rho>''))|}, finsert (Inr \<rho>'') V\<^sub>1)"
    using neq by (intro etype0.intros) (auto simp: V\<^sub>1_def p)
  moreover have "{||} |\<union>| pair_eqs ?m ?m' |\<union>|
      {|Upair (TEnv (Env fmempty \<rho>)) (TEnv (Env (bdiff ?m' ?m) \<rho>'')),
        Upair (TEnv (Env fmempty \<rho>')) (TEnv (Env (bdiff ?m ?m') \<rho>''))|} = \<E>\<^sub>2"
    by (simp add: bdiff_def pair_eqs_def \<E>\<^sub>2_def)
  ultimately show "etype0 (\<E>\<^sub>1, V\<^sub>1) (\<E>\<^sub>2, finsert (Inr \<rho>'') V\<^sub>1)"
    by (simp only: e)
  have s1: "solved_in \<E>\<^sub>2 (Inr \<rho>) (TEnv (\<lbrace>1 : TVar 1\<rbrace> (Env fmempty \<rho>'')))"
    using neq by (simp add: solved_in_def \<E>\<^sub>2_def p valid_vsubst_Inr valid_esingle_iff finsert_fminus_if
        fmmap_fmupd)
  have s2: "solved_in \<E>\<^sub>2 (Inr \<rho>') (TEnv (\<lbrace>0 : TVar 0\<rbrace> (Env fmempty \<rho>'')))"
    using neq by (simp add: solved_in_def \<E>\<^sub>2_def p valid_vsubst_Inr valid_esingle_iff finsert_fminus_if
        fmmap_fmupd)
  show "solved \<E>\<^sub>2"
    unfolding solved_def eq_solved_def
  proof (intro allI impI)
    fix x
    assume "x |\<in>| \<E>\<^sub>2"
    then have "x = Upair (var_ty (Inr \<rho>)) (TEnv (\<lbrace>1 : TVar 1\<rbrace> (Env fmempty \<rho>''))) \<or>
        x = Upair (var_ty (Inr \<rho>')) (TEnv (\<lbrace>0 : TVar 0\<rbrace> (Env fmempty \<rho>'')))"
      by (simp add: \<E>\<^sub>2_def)
    then show "\<exists>v T. x = Upair (var_ty v) T \<and> solved_in \<E>\<^sub>2 v T"
      using s1 s2 by blast
  qed
qed

lemma SN_at_normal_exists:
  assumes "SN_at R a"
  shows "\<exists>b. R\<^sup>*\<^sup>* a b \<and> normal R b"
  using assms
proof (induction rule: SN_at_induct)
  case (step a)
  show ?case
  proof (cases "normal R a")
    case True
    then show ?thesis
      by blast
  next
    case False
    then obtain b where ab: "R a b"
      by (auto simp: normal_def)
    then obtain c where "R\<^sup>*\<^sup>* b c" and "normal R c"
      using step(2) by blast
    then show ?thesis
      using ab by (meson converse_rtranclp_into_rtranclp)
  qed
qed

end
