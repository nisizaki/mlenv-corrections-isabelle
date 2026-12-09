theory Paper_Comparison
  imports P1_Syntax_Directed MLEnv2.Syntax_Directed
begin

section \<open>The extended type system contains the type system of the paper\<close>

text \<open>
  The theories \<open>P1_Polytypes\<close>, \<open>P1_ML_Typing\<close>, \<open>P1_Generic_Instance\<close> and
  \<open>P1_Syntax_Directed\<close> are copies of the theories \<open>Polytypes\<close>, \<open>ML_Typing\<close>,
  \<open>Generic_Instance\<close> and \<open>Syntax_Directed\<close> of the session \<open>MLEnv\<close> (part 1: the type system
  of the paper with the corrections G1--G49).  Only their theory names and imports are changed,
  so that they can be loaded together with the session \<open>MLEnv2\<close> (part 2: the extended type
  system).  Both share the terms and the monotypes of the base session.

  Every scheme of part 1 is a scheme of part 2 with a free tail (\<open>emb\<close>).  We show that every
  judgement \<open>\<epsilon> \<triangleright> M : A\<close> of the syntax-directed type system of part 1 is a judgement of the
  syntax-directed type system of part 2 with the context \<open>emb_env \<epsilon>\<close> and the same type.
  Names of part 1 are qualified with \<open>P1_\<close>; names of part 2 with the theory names of
  \<open>MLEnv2\<close>.
\<close>

subsection \<open>The embedding of the schemes\<close>

primrec emb :: "P1_Polytypes.sty \<Rightarrow> Polytypes.sty"
  and emb_env :: "P1_Polytypes.senv \<Rightarrow> Polytypes.senv" where
  "emb (P1_Polytypes.SVar \<alpha>) = Polytypes.SVar \<alpha>"
| "emb (P1_Polytypes.SBnd i) = Polytypes.SBnd i"
| "emb (P1_Polytypes.SEnv e) = Polytypes.SEnv (emb_env e)"
| "emb (P1_Polytypes.SFun s t) = Polytypes.SFun (emb s) (emb t)"
| "emb_env (P1_Polytypes.SE m \<rho>) = Polytypes.SE (fmmap emb m) (TFree \<rho>)"

lemma emb_smono [simp]: "emb (P1_Polytypes.smono A) = Polytypes.smono A"
  and emb_env_smono [simp]: "emb_env (P1_Polytypes.smono_env E) = Polytypes.smono_env E"
proof (induction A and E)
  case (Env m \<rho>)
  have "fmmap (emb \<circ> P1_Polytypes.smono) m = fmmap Polytypes.smono m"
    by (rule fmap.map_cong0) (simp add: Env.IH)
  then show ?case by (simp add: fmap.map_comp)
qed simp_all

lemma valid_emb [simp]: "Polytypes.valid_sty (emb s) \<longleftrightarrow> P1_Polytypes.valid_sty s"
  and valid_emb_env [simp]: "Polytypes.valid_senv (emb_env e) \<longleftrightarrow> P1_Polytypes.valid_senv e"
proof (induction s and e)
  case (SE m \<rho>)
  then show ?case by (auto simp: fmlookup_ran'_iff)
qed simp_all

text \<open>A valid instantiation of part 1 (a function on the bound indices) gives a valid
  instantiation of part 2, with the same instances on the embedded schemes.\<close>

definition p1_inst :: "(nat \<Rightarrow> ty) \<Rightarrow> subst" where
  "p1_inst f = (f, snd id_subst)"

lemma valid_inst_p1_inst: "\<forall>i. valid_ty (f i) \<Longrightarrow> valid_inst (p1_inst f)"
  using valid_inst_id by (simp add: valid_inst_def p1_inst_def id_subst_def)

lemma sinst_emb [simp]: "Polytypes.sinst (p1_inst f) (emb s) = P1_Polytypes.sinst f s"
  and sinst_env_emb [simp]:
    "Polytypes.sinst_env (p1_inst f) (emb_env e) = P1_Polytypes.sinst_env f e"
proof (induction s and e)
  case (SE m \<rho>)
  have "fmmap (Polytypes.sinst (p1_inst f) \<circ> emb) m = fmmap (P1_Polytypes.sinst f) m"
    by (rule fmap.map_cong0) (simp add: SE.IH)
  then show ?case by (simp add: fmap.map_comp)
qed (simp_all add: p1_inst_def)

lemma tail_only_emb_env [simp]: "tail_only (emb_env e)"
  by (cases e) simp

text \<open>The general type variables of an embedded scheme are those of part 1.\<close>

lemma Ftv_emb: "Inl \<alpha> \<in> Polytypes.Ftv (emb s) \<longleftrightarrow> \<alpha> \<in> P1_Polytypes.Ftv s"
  and Ftv_env_emb: "Inl \<alpha> \<in> Polytypes.Ftv_env (emb_env e) \<longleftrightarrow> \<alpha> \<in> P1_Polytypes.Ftv_env e"
proof (induction s and e)
  case (SE m \<rho>)
  then show ?case by (auto simp: fmran'_alt_def[symmetric] fmlookup_ran'_iff)
qed simp_all

subsection \<open>The closures\<close>

text \<open>The closure of part 1 quantifies the general type variables that the closure of
  part 2 quantifies, and no environment type variable.  So it is the closure of part 2 with
  more avoided variables.\<close>

lemma emb_sclose_map:
  "emb (P1_Polytypes.sclose_map g (P1_Polytypes.smono A)) =
     Polytypes.sclose_map g Map.empty (Polytypes.smono A)"
  and emb_sclose_map_env:
  "emb_env (P1_Polytypes.sclose_map_env g (P1_Polytypes.smono_env E)) =
     Polytypes.sclose_map_env g Map.empty (Polytypes.smono_env E)"
proof (induction A and E)
  case (TVar \<beta>)
  then show ?case by (simp split: option.split)
next
  case (Env m \<rho>)
  have "fmmap (emb \<circ> (P1_Polytypes.sclose_map g \<circ> P1_Polytypes.smono)) m =
      fmmap (Polytypes.sclose_map g Map.empty \<circ> Polytypes.smono) m"
    by (rule fmap.map_cong0) (simp add: Env.IH)
  then show ?case by (simp add: fmap.map_comp)
qed simp_all

definition p1_avoid :: "envty \<Rightarrow> tvar set \<Rightarrow> (tvar + evar) set" where
  "p1_avoid H F = - (Inl ` P1_Syntax_Directed.clos_vars H F)"

lemma clos_vars_p1_avoid:
  "Syntax_Directed.clos_vars H (p1_avoid H F) = Inl ` P1_Syntax_Directed.clos_vars H F"
  by (auto simp: Syntax_Directed.clos_vars_def p1_avoid_def one_place_def
      P1_Syntax_Directed.clos_vars_def)

lemma emb_env_closure:
  "emb_env (P1_Syntax_Directed.closure H F) = Syntax_Directed.closure H (p1_avoid H F)"
proof -
  have g: "P1_Syntax_Directed.clos_map H F = gen_tmap (Inl ` P1_Syntax_Directed.clos_vars H F)"
    by (auto simp: P1_Syntax_Directed.clos_map_def gen_tmap_def fun_eq_iff)
  have h: "gen_emap (Inl ` P1_Syntax_Directed.clos_vars H F) = Map.empty"
    by (auto simp: gen_emap_def fun_eq_iff)
  show ?thesis
    unfolding P1_Syntax_Directed.closure_def Syntax_Directed.closure_def clos_vars_p1_avoid
    by (simp add: emb_sclose_map_env g h)
qed

lemma Ftv_env_subset_p1_avoid:
  "Polytypes.Ftv_env (emb_env \<epsilon>) \<subseteq> p1_avoid H (P1_Polytypes.Ftv_env \<epsilon>)"
proof
  fix v
  assume v: "v \<in> Polytypes.Ftv_env (emb_env \<epsilon>)"
  show "v \<in> p1_avoid H (P1_Polytypes.Ftv_env \<epsilon>)"
  proof (cases v)
    case (Inl \<alpha>)
    then have "\<alpha> \<in> P1_Polytypes.Ftv_env \<epsilon>" using v Ftv_env_emb by blast
    then show ?thesis using Inl by (auto simp: p1_avoid_def P1_Syntax_Directed.clos_vars_def)
  qed (auto simp: p1_avoid_def)
qed

subsection \<open>The main theorem\<close>

theorem p1_sdtyping_emb:
  "P1_Syntax_Directed.sdtyping \<epsilon> M A \<Longrightarrow> Syntax_Directed.sdtyping (emb_env \<epsilon>) M A"
proof (induction rule: P1_Syntax_Directed.sdtyping.induct)
  case (Var m x \<sigma> \<rho> f)
  show ?case
  proof (rule Syntax_Directed.sdtyping.Var)
    show "Polytypes.valid_senv (emb_env (P1_Polytypes.SE m \<rho>))" using Var.hyps(2) by simp
    show "valid_inst (p1_inst f)" using Var.hyps(3) by (rule valid_inst_p1_inst)
    have "Polytypes.sinst_env (p1_inst f) (emb_env (P1_Polytypes.SE m \<rho>)) =
        Env (fmmap (P1_Polytypes.sinst f) m) \<rho>"
      by (simp only: sinst_env_emb) simp
    then show "elookup (Polytypes.sinst_env (p1_inst f) (emb_env (P1_Polytypes.SE m \<rho>))) x =
        Some (P1_Polytypes.sinst f \<sigma>)"
      using Var.hyps(1) by simp
  qed simp
next
  case (Lam x A m \<rho> M B c)
  show ?case
    using Syntax_Directed.sdtyping.Lam[of x A "fmmap emb m" "TFree \<rho>" M B "emb c"] Lam
    by (simp add: fmmap_fmupd)
next
  case (App \<epsilon> M A B N)
  then show ?case by (auto intro: Syntax_Directed.sdtyping.App)
next
  case (Id \<epsilon> f)
  have "Syntax_Directed.sdtyping (emb_env \<epsilon>) Id
      (TEnv (Polytypes.sinst_env (p1_inst f) (emb_env \<epsilon>)))"
    using Id by (intro Syntax_Directed.sdtyping.Id valid_inst_p1_inst) simp_all
  then show ?case by simp
next
  case (Comp \<epsilon> N H M A)
  have N: "Syntax_Directed.sdtyping (emb_env \<epsilon>) N (TEnv H)" by (rule Comp.IH(1))
  then have vH: "valid_env H"
    using Syntax_Directed.sdtyping_valid by fastforce
  have "Syntax_Directed.sdtyping (Syntax_Directed.closure H (p1_avoid H (P1_Polytypes.Ftv_env \<epsilon>))) M A"
    using Comp.IH(2) by (simp add: emb_env_closure)
  then have "Syntax_Directed.sdtyping (Syntax_Directed.closure H (Polytypes.Ftv_env (emb_env \<epsilon>))) M A"
  proof (rule Lemma_3)
    show "Syntax_Directed.closure H (Polytypes.Ftv_env (emb_env \<epsilon>)) \<preceq>\<^sub>e
        Syntax_Directed.closure H (p1_avoid H (P1_Polytypes.Ftv_env \<epsilon>))"
      by (rule closure_gen_inst_mono) (rule Ftv_env_subset_p1_avoid)
    show "Polytypes.valid_senv (Syntax_Directed.closure H (Polytypes.Ftv_env (emb_env \<epsilon>)))"
      using vH by simp
    show "tail_only (Syntax_Directed.closure H (Polytypes.Ftv_env (emb_env \<epsilon>)))"
      by (rule tail_only_closure)
  qed
  with N show ?case by (rule Syntax_Directed.sdtyping.Comp)
next
  case (Extn \<epsilon> M A N x C H)
  then show ?case by (auto intro: Syntax_Directed.sdtyping.Extn)
qed

subsection \<open>The ML-polymorphic type systems\<close>

text \<open>An environment polytype of part 1 is one of part 2 with a free tail.\<close>

primrec emb_ep :: "P1_Polytypes.envpoly \<Rightarrow> Polytypes.envpoly" where
  "emb_ep (P1_Polytypes.EP m \<rho>) = Polytypes.EP (fmmap emb m) (PFree \<rho>)"

lemma dist_emb_env: "Syntax_Directed.dist (emb_env e) = emb_ep (P1_Syntax_Directed.dist e)"
  by (cases e) simp

lemma emb_srename: "emb (P1_Polytypes.srename g s) = Polytypes.srename g (\<lambda>\<rho>. \<rho>) (emb s)"
  and emb_srename_env:
    "emb_env (P1_Polytypes.srename_env g e) = Polytypes.srename_env g (\<lambda>\<rho>. \<rho>) (emb_env e)"
proof (induction s and e)
  case (SE m \<rho>)
  have "fmmap (emb \<circ> P1_Polytypes.srename g) m = fmmap (Polytypes.srename g (\<lambda>\<rho>. \<rho>) \<circ> emb) m"
    by (rule fmap.map_cong0) (simp add: SE.IH)
  then show ?case by (simp add: fmap.map_comp)
qed simp_all

lemma emb_ep_rename:
  "emb_ep (P1_ML_Typing.ep_rename ks \<Gamma>) = ML_Typing.ep_rename ks (\<lambda>_ \<rho>. \<rho>) (emb_ep \<Gamma>)"
  by (cases \<Gamma>) (auto intro!: fmap_ext simp: P1_ML_Typing.ep_rename_def ML_Typing.ep_rename_def
      emb_srename option.map_comp o_def)

lemma ren_ok_emb_ep: "ren_ok (\<lambda>x i. prod_encode (x, i)) (\<lambda>_ \<rho>. \<rho>) (emb_ep \<Gamma>)"
  by (simp add: ren_ok_def pvar_keep_fun_def Syntax_Directed.inj_prod_encode_Pair)

text \<open>A judgement of the syntax-directed type system of part 1 with the context
  \<open>collect(\<Gamma>)\<close> gives the judgement of the ML-polymorphic type system of part 2 with the
  context \<open>\<Gamma>\<close>, through Lemma 4 of part 2.\<close>

lemma p1_sdtyping_collect_emb:
  assumes "P1_Syntax_Directed.sdtyping (P1_Syntax_Directed.qcollect \<Gamma>) M A"
  shows "ML_Typing.mltyping (emb_ep \<Gamma>) M (ML_Typing.ug (Polytypes.smono A))"
proof -
  have "Syntax_Directed.sdtyping (emb_env (P1_Syntax_Directed.qcollect \<Gamma>)) M A"
    using assms by (rule p1_sdtyping_emb)
  then have "ML_Typing.mltyping (Syntax_Directed.dist (emb_env (P1_Syntax_Directed.qcollect \<Gamma>)))
      M (ML_Typing.ug (Polytypes.smono A))"
    by (rule Syntax_Directed.Lemma_4)
  moreover have "Syntax_Directed.dist (emb_env (P1_Syntax_Directed.qcollect \<Gamma>)) =
      ML_Typing.ep_rename (\<lambda>x i. prod_encode (x, i)) (\<lambda>_ \<rho>. \<rho>) (emb_ep \<Gamma>)"
    by (simp add: dist_emb_env P1_Syntax_Directed.dist_collect emb_ep_rename)
  ultimately show ?thesis
    using mltyping_ctx_rename_iff[OF ren_ok_emb_ep] by simp
qed

text \<open>Every monomorphic instance \<open>A\<close> of a type that the type system of part 1 derives is a type
  that the type system of part 2 derives, in the embedded context.\<close>

theorem p1_mltyping_emb:
  assumes "P1_ML_Typing.mltyping \<Gamma> M \<A>"
    and "P1_Generic_Instance.gen_inst \<A> (P1_ML_Typing.ug (P1_Polytypes.smono A))"
  shows "ML_Typing.mltyping (emb_ep \<Gamma>) M (ML_Typing.ug (Polytypes.smono A))"
  using P1_Syntax_Directed.Lemma_6[OF assms] by (rule p1_sdtyping_collect_emb)

text \<open>So every term that is typable in part 1 is typable in part 2.\<close>

corollary p1_typable_emb:
  assumes "P1_ML_Typing.mltyping \<Gamma> M \<A>"
  shows "\<exists>A. ML_Typing.mltyping (emb_ep \<Gamma>) M (ML_Typing.ug (Polytypes.smono A))"
proof -
  obtain A where "P1_Syntax_Directed.sdtyping (P1_Syntax_Directed.qcollect \<Gamma>) M A"
    using assms P1_Syntax_Directed.typable_iff_sdtypable by blast
  then show ?thesis by (blast intro: p1_sdtyping_collect_emb)
qed

end
