theory P1_ML_Typing
  imports P1_Polytypes
begin

section \<open>The ML-polymorphic type system of \<open>ML\<^sub>e\<^sub>n\<^sub>v\<close> (Sections 3.3 and 3.4)\<close>

text \<open>
  Definition 16, the examples of Section 3.3 and the let-expression of Section 3.4, following
  \<^verbatim>\<open>md/3-3-revised.md\<close> (notes G14--G17) and \<^verbatim>\<open>md/3-4-revised.md\<close> (notes G18, G19).

  A judgement \<open>\<Gamma> \<turnstile> M : \<E>\<close> has an environment polytype \<open>\<Gamma>\<close> and a united polytype \<open>\<E>\<close>
  (note G14).  A general polytype \<open>\<sigma>\<close> enters a judgement as \<open>ug \<sigma>\<close>, the united polytype in
  which an environment monotype is identified with the corresponding environment polytype
  (note G11).  So a rule that gives an environment type as a general monotype (Lam, App, Var)
  and a rule that takes an environment polytype (Comp, Extn, EnvGen, EnvInst) fit together
  without conversions, and every derivable judgement has a type in the normal form of
  \<open>ucanon\<close> (\<open>mltyping_ucanon\<close>).

  With locally nameless schemes, rule TypeGen closes the free type variable \<open>\<alpha>\<close> at a bound
  index \<open>i\<close> that does not occur in \<open>\<sigma>\<close> (\<open>sclose \<alpha> i \<sigma>\<close> is \<open>\<forall>\<alpha>.\<sigma>\<close>), and rule TypeInst
  instantiates one bound index (for \<open>\<forall>\<alpha>.\<sigma>\<close> with \<open>\<alpha>\<close> as the index \<open>i\<close>, \<open>sopen i A\<close> gives
  \<open>\<sigma>[\<alpha> := A]\<close>).  Rules EnvGen and EnvInst do the same in one binding of an environment
  polytype.  Any new index may be used, so schemes that differ only in the numbering of
  their indices are typed alike.  As note G16 requires, the rules state the well-formedness
  of the environment polytypes and types that they introduce: the context of rules Var and
  Id, the polytype \<open>\<sigma>\<close> of rule Lam, and the monotype \<open>A\<close> of rules TypeInst and EnvInst.  The
  other environment polytypes and types are well formed because those of the premises are
  (\<open>mltyping_valid_ctx\<close>, \<open>mltyping_valid\<close>).

  The simple typing of the base session (theory \<open>Typing\<close>) is contained in this system
  (\<open>typing_imp_mltyping\<close>).  The converse does not hold even for monomorphic contexts and
  types: the polymorphic example of Section 3.3 has both.  The notation \<open>\<turnstile>\<close> of the simple
  typing is removed here.
\<close>

no_notation typing ("_ \<turnstile> _ : _" [51, 51, 51] 50)

subsection \<open>General polytypes as united polytypes\<close>

definition ug :: "sty \<Rightarrow> upoly" where
  "ug \<sigma> = ucanon (UGen \<sigma>)"

lemma ug_smono_env [simp]: "ug (SEnv (smono_env E)) = UEnv (ep_mono E)"
  by (simp add: ug_def)

lemma ug_inject [simp]: "ug \<sigma> = ug \<tau> \<longleftrightarrow> \<sigma> = \<tau>"
  by (auto simp: ug_def ucanon_eq_iff doubleton_eq_iff)

lemma ug_eq_UEnv_iff: "ug \<sigma> = UEnv \<Gamma> \<longleftrightarrow> (\<exists>E. \<sigma> = smono (TEnv E) \<and> \<Gamma> = ep_mono E)"
proof
  assume eq: "ug \<sigma> = UEnv \<Gamma>"
  then have "ucanon (UGen \<sigma>) = ucanon (UEnv \<Gamma>)"
    by (simp add: ug_def)
  then have "UGen \<sigma> = UEnv \<Gamma> \<or> (\<exists>E. {UGen \<sigma>, UEnv \<Gamma>} = {UGen (smono (TEnv E)), UEnv (ep_mono E)})"
    by (simp only: ucanon_eq_iff)
  then show "\<exists>E. \<sigma> = smono (TEnv E) \<and> \<Gamma> = ep_mono E"
    by (auto simp: doubleton_eq_iff)
qed auto

lemma ug_UGen: "(\<And>E. \<sigma> \<noteq> smono (TEnv E)) \<Longrightarrow> ug \<sigma> = UGen \<sigma>"
proof -
  assume ne: "\<And>E. \<sigma> \<noteq> smono (TEnv E)"
  have "ucanon (UGen \<sigma>) = UGen \<sigma>"
  proof (cases "UGen \<sigma>" rule: ucanon.cases)
    case (1 m \<rho>)
    show ?thesis
    proof (cases "sbnd_env (SE m \<rho>) = {}")
      case True
      then obtain E where "SE m \<rho> = smono_env E"
        using sbnd_env_empty_iff by blast
      with 1 ne show ?thesis
        by (metis smono.simps(2) upoly.inject(1))
    next
      case False
      with 1 show ?thesis by (simp only: ucanon.simps if_False)
    qed
  qed auto
  then show ?thesis by (simp add: ug_def)
qed

lemma ucanon_ug [simp]: "ucanon (ug \<sigma>) = ug \<sigma>"
  by (simp add: ug_def)

lemma valid_u_ug [simp]: "valid_u (ug \<sigma>) \<longleftrightarrow> valid_sty \<sigma>"
  by (simp add: ug_def)

lemma Ftv_u_ug [simp]: "Ftv_u (ug \<sigma>) = Ftv \<sigma>"
  by (simp add: ug_def)

lemma ep_mono_ext: "ep_mono (\<lbrace>x : A\<rbrace> E) = \<lblot>x : smono A\<rblot> (ep_mono E)"
  by (cases E) (simp add: fmmap_fmupd)

lemma epdom_ep_mono [simp]: "epdom (ep_mono E) = edom E"
  and eprow_ep_mono [simp]: "eprow (ep_mono E) = erow E"
  by (cases E; simp)+

subsection \<open>Definition 16: the typing rules\<close>

inductive mltyping :: "envpoly \<Rightarrow> trm \<Rightarrow> upoly \<Rightarrow> bool"  ("_ \<turnstile> _ : _" [51, 51, 51] 50) where
  Var: "x |\<notin>| epdom \<Gamma> \<Longrightarrow> valid_ep (\<lblot>x : \<sigma>\<rblot> \<Gamma>) \<Longrightarrow> \<lblot>x : \<sigma>\<rblot> \<Gamma> \<turnstile> Var x : ug \<sigma>"
| Lam: "\<lblot>x : smono A\<rblot> \<Gamma> \<turnstile> M : ug (smono B) \<Longrightarrow> x |\<notin>| epdom \<Gamma> \<Longrightarrow> valid_sty \<sigma> \<Longrightarrow>
    \<lblot>x : \<sigma>\<rblot> \<Gamma> \<turnstile> Lam x M : ug (smono (A \<rightarrow> B))"
| App: "\<Gamma> \<turnstile> M : ug (smono (A \<rightarrow> B)) \<Longrightarrow> \<Gamma> \<turnstile> N : ug (smono A) \<Longrightarrow> \<Gamma> \<turnstile> App M N : ug (smono B)"
| Id: "valid_ep \<Gamma> \<Longrightarrow> \<Gamma> \<turnstile> Id : UEnv \<Gamma>"
| Extn: "\<Gamma> \<turnstile> M : ug \<sigma> \<Longrightarrow> \<Gamma> \<turnstile> N : UEnv (\<lblot>x : \<tau>\<rblot> \<Gamma>') \<Longrightarrow> x |\<notin>| epdom \<Gamma>' \<Longrightarrow>
    \<Gamma> \<turnstile> Extn M x N : UEnv (\<lblot>x : \<sigma>\<rblot> \<Gamma>')"
| Comp: "\<Gamma> \<turnstile> N : UEnv \<Gamma>' \<Longrightarrow> \<Gamma>' \<turnstile> M : \<E> \<Longrightarrow> \<Gamma> \<turnstile> Comp M N : \<E>"
| TypeGen: "\<Gamma> \<turnstile> M : ug \<sigma> \<Longrightarrow> \<alpha> \<notin> Ftv_ep \<Gamma> \<Longrightarrow> i \<notin> sbnd \<sigma> \<Longrightarrow> \<Gamma> \<turnstile> M : ug (sclose \<alpha> i \<sigma>)"
| TypeInst: "\<Gamma> \<turnstile> M : ug \<sigma> \<Longrightarrow> valid_ty A \<Longrightarrow> \<Gamma> \<turnstile> M : ug (sopen i A \<sigma>)"
| EnvGen: "\<Gamma> \<turnstile> M : UEnv (\<lblot>x : \<sigma>\<rblot> \<Gamma>') \<Longrightarrow> x |\<notin>| epdom \<Gamma>' \<Longrightarrow>
    \<alpha> \<notin> Ftv_ep \<Gamma> \<union> Ftv_ep \<Gamma>' \<Longrightarrow> i \<notin> sbnd \<sigma> \<Longrightarrow> \<Gamma> \<turnstile> M : UEnv (\<lblot>x : sclose \<alpha> i \<sigma>\<rblot> \<Gamma>')"
| EnvInst: "\<Gamma> \<turnstile> M : UEnv (\<lblot>x : \<sigma>\<rblot> \<Gamma>') \<Longrightarrow> x |\<notin>| epdom \<Gamma>' \<Longrightarrow> valid_ty A \<Longrightarrow>
    \<Gamma> \<turnstile> M : UEnv (\<lblot>x : sopen i A \<sigma>\<rblot> \<Gamma>')"

lemmas Definition_16 = mltyping.intros

subsection \<open>Well-formedness of judgements\<close>

text \<open>The context of a derivable judgement is well formed, and so is its type (note G16).  The
  type is in the normal form of \<open>ucanon\<close>.\<close>

lemma mltyping_valid_ctx: "\<Gamma> \<turnstile> M : \<E> \<Longrightarrow> valid_ep \<Gamma>"
proof (induction rule: mltyping.induct)
  case (Lam x A \<Gamma> M B \<sigma>)
  then show ?case by (simp add: valid_ep_ext)
qed simp_all

lemma mltyping_valid: "\<Gamma> \<turnstile> M : \<E> \<Longrightarrow> valid_u \<E>"
proof (induction rule: mltyping.induct)
  case (Var x \<Gamma> \<sigma>)
  then show ?case by (simp add: valid_ep_ext)
next
  case (Lam x A \<Gamma> M B \<sigma>)
  then have "valid_ep (\<lblot>x : smono A\<rblot> \<Gamma>)" by (blast dest: mltyping_valid_ctx)
  with Lam show ?case by (simp add: valid_ep_ext)
next
  case (Extn \<Gamma> M \<sigma> N x \<tau> \<Gamma>')
  then show ?case by (simp add: valid_ep_ext)
next
  case (TypeInst \<Gamma> M \<sigma> A i)
  then show ?case by (simp add: valid_sopen)
next
  case (EnvGen \<Gamma> M x \<sigma> \<Gamma>' \<alpha> i)
  then show ?case by (simp add: valid_ep_ext)
next
  case (EnvInst \<Gamma> M x \<sigma> \<Gamma>' A i)
  then show ?case by (simp add: valid_ep_ext valid_sopen)
qed simp_all

lemma mltyping_ucanon: "\<Gamma> \<turnstile> M : \<E> \<Longrightarrow> ucanon \<E> = \<E>"
  by (induction rule: mltyping.induct) simp_all

subsection \<open>The examples of Section 3.3\<close>

text \<open>An environment type variable \<open>\<rho>\<close> is the environment polytype \<open>EP fmempty \<rho>\<close> without
  bindings.  The examples assume \<open>x, f \<in> PVar(\<rho>)\<close> (note G16) and \<open>f \<noteq> x\<close>.\<close>

abbreviation eprho :: "evar \<Rightarrow> envpoly" where
  "eprho \<rho> \<equiv> EP fmempty \<rho>"

lemma example_3_3_Lam_Var:
  assumes "x |\<in>| pvar \<rho>"
  shows "\<lblot>x : SVar \<gamma>\<rblot> eprho \<rho> \<turnstile> Lam x (Var x) : ug (smono (TVar \<alpha> \<rightarrow> TVar \<alpha>))"
proof (rule mltyping.Lam)
  show "\<lblot>x : smono (TVar \<alpha>)\<rblot> eprho \<rho> \<turnstile> Var x : ug (smono (TVar \<alpha>))"
    by (rule mltyping.Var) (use assms in simp_all)
qed simp_all

lemma example_3_3_Lam_Lam_Var:
  assumes "x |\<in>| pvar \<rho>"
  shows "\<lblot>x : SVar \<gamma>\<rblot> eprho \<rho> \<turnstile> Lam x (Lam x (Var x)) : ug (smono (TVar \<beta> \<rightarrow> TVar \<alpha> \<rightarrow> TVar \<alpha>))"
proof (rule mltyping.Lam)
  show "\<lblot>x : smono (TVar \<beta>)\<rblot> eprho \<rho> \<turnstile> Lam x (Var x) : ug (smono (TVar \<alpha> \<rightarrow> TVar \<alpha>))"
    using example_3_3_Lam_Var[OF assms, of \<beta> \<alpha>] by simp
qed simp_all

text \<open>The polymorphic example: \<open>(\<lambda>f.id)(\<lambda>x.x)\<close> and \<open>(f f) \<circ> ((\<lambda>f.id)(\<lambda>x.x))\<close>.  The type of
  \<open>\<lambda>f.id\<close> is taken with \<open>\<beta> := \<alpha> \<rightarrow> \<alpha>\<close> (note G17).  Rule EnvGen needs \<open>\<alpha> \<noteq> \<gamma>\<^sub>1, \<gamma>\<^sub>2\<close>; the bound
  \<open>\<alpha>\<close> of \<open>\<forall>\<alpha>.\<alpha> \<rightarrow> \<alpha>\<close> is the index 0, and \<open>\<alpha>'\<close> is any type variable.\<close>

context
  fixes f x :: var and \<rho> :: evar and \<alpha> \<alpha>' \<gamma>\<^sub>1 \<gamma>\<^sub>2 :: tvar
  assumes fx: "f \<noteq> x" and pv: "f |\<in>| pvar \<rho>" "x |\<in>| pvar \<rho>"
    and \<alpha>\<gamma>: "\<alpha> \<noteq> \<gamma>\<^sub>1" "\<alpha> \<noteq> \<gamma>\<^sub>2"
begin

lemma example_3_3_lam_f_id:
  "\<lblot>f : SVar \<gamma>\<^sub>1\<rblot> \<lblot>x : SVar \<gamma>\<^sub>2\<rblot> eprho \<rho> \<turnstile> Lam f Id :
     ug (smono ((TVar \<alpha> \<rightarrow> TVar \<alpha>) \<rightarrow> TEnv (\<lbrace>f : TVar \<alpha> \<rightarrow> TVar \<alpha>\<rbrace> \<lbrace>x : TVar \<gamma>\<^sub>2\<rbrace> Env fmempty \<rho>)))"
proof (rule mltyping.Lam)
  let ?\<Gamma> = "\<lblot>f : smono (TVar \<alpha> \<rightarrow> TVar \<alpha>)\<rblot> \<lblot>x : SVar \<gamma>\<^sub>2\<rblot> eprho \<rho>"
  have "ep_mono (\<lbrace>f : TVar \<alpha> \<rightarrow> TVar \<alpha>\<rbrace> \<lbrace>x : TVar \<gamma>\<^sub>2\<rbrace> Env fmempty \<rho>) = ?\<Gamma>"
    by (simp add: fmmap_fmupd)
  moreover have "?\<Gamma> \<turnstile> Id : UEnv ?\<Gamma>"
    using fx pv by (intro mltyping.Id) (simp add: valid_ep_ext)
  ultimately show "?\<Gamma> \<turnstile> Id :
      ug (smono (TEnv (\<lbrace>f : TVar \<alpha> \<rightarrow> TVar \<alpha>\<rbrace> \<lbrace>x : TVar \<gamma>\<^sub>2\<rbrace> Env fmempty \<rho>)))"
    by (simp only: smono.simps ug_smono_env)
qed (use fx in simp_all)

lemma example_3_3_lam_x_x:
  "\<lblot>f : SVar \<gamma>\<^sub>1\<rblot> \<lblot>x : SVar \<gamma>\<^sub>2\<rblot> eprho \<rho> \<turnstile> Lam x (Var x) : ug (smono (TVar \<alpha> \<rightarrow> TVar \<alpha>))"
proof -
  have "\<lblot>x : SVar \<gamma>\<^sub>2\<rblot> \<lblot>f : SVar \<gamma>\<^sub>1\<rblot> eprho \<rho> \<turnstile> Lam x (Var x) : ug (smono (TVar \<alpha> \<rightarrow> TVar \<alpha>))"
  proof (rule mltyping.Lam)
    show "\<lblot>x : smono (TVar \<alpha>)\<rblot> \<lblot>f : SVar \<gamma>\<^sub>1\<rblot> eprho \<rho> \<turnstile> Var x : ug (smono (TVar \<alpha>))"
      by (rule mltyping.Var) (use fx pv in \<open>simp_all add: valid_ep_ext\<close>)
  qed (use fx in simp_all)
  then show ?thesis
    using fx by (simp add: fmupd_reorder_neq)
qed

text \<open>\<open>{f : \<gamma>\<^sub>1}{x : \<gamma>\<^sub>2}\<rho> \<turnstile> (\<lambda>f.id)(\<lambda>x.x) : {f : \<alpha> \<rightarrow> \<alpha>}{x : \<gamma>\<^sub>2}\<rho>\<close>.\<close>

lemma example_3_3_app:
  "\<lblot>f : SVar \<gamma>\<^sub>1\<rblot> \<lblot>x : SVar \<gamma>\<^sub>2\<rblot> eprho \<rho> \<turnstile> App (Lam f Id) (Lam x (Var x)) :
     UEnv (\<lblot>f : smono (TVar \<alpha> \<rightarrow> TVar \<alpha>)\<rblot> \<lblot>x : SVar \<gamma>\<^sub>2\<rblot> eprho \<rho>)"
proof -
  have "\<lblot>f : SVar \<gamma>\<^sub>1\<rblot> \<lblot>x : SVar \<gamma>\<^sub>2\<rblot> eprho \<rho> \<turnstile> App (Lam f Id) (Lam x (Var x)) :
      ug (smono (TEnv (\<lbrace>f : TVar \<alpha> \<rightarrow> TVar \<alpha>\<rbrace> \<lbrace>x : TVar \<gamma>\<^sub>2\<rbrace> Env fmempty \<rho>)))"
    by (rule mltyping.App[OF example_3_3_lam_f_id example_3_3_lam_x_x])
  moreover have "ug (smono (TEnv (\<lbrace>f : TVar \<alpha> \<rightarrow> TVar \<alpha>\<rbrace> \<lbrace>x : TVar \<gamma>\<^sub>2\<rbrace> Env fmempty \<rho>))) =
      UEnv (\<lblot>f : smono (TVar \<alpha> \<rightarrow> TVar \<alpha>)\<rblot> \<lblot>x : SVar \<gamma>\<^sub>2\<rblot> eprho \<rho>)"
    by (simp only: smono.simps ug_smono_env ep_mono_ext ep_mono_Env fmmap_empty)
  ultimately show ?thesis
    by (simp only:)
qed

text \<open>Rule EnvGen: \<open>{f : \<gamma>\<^sub>1}{x : \<gamma>\<^sub>2}\<rho> \<turnstile> (\<lambda>f.id)(\<lambda>x.x) : {f : \<forall>\<alpha>.\<alpha> \<rightarrow> \<alpha>}{x : \<gamma>\<^sub>2}\<rho>\<close>.\<close>

lemma example_3_3_envgen:
  "\<lblot>f : SVar \<gamma>\<^sub>1\<rblot> \<lblot>x : SVar \<gamma>\<^sub>2\<rblot> eprho \<rho> \<turnstile> App (Lam f Id) (Lam x (Var x)) :
     UEnv (\<lblot>f : SFun (SBnd 0) (SBnd 0)\<rblot> \<lblot>x : SVar \<gamma>\<^sub>2\<rblot> eprho \<rho>)"
proof -
  have "\<lblot>f : SVar \<gamma>\<^sub>1\<rblot> \<lblot>x : SVar \<gamma>\<^sub>2\<rblot> eprho \<rho> \<turnstile> App (Lam f Id) (Lam x (Var x)) :
      UEnv (\<lblot>f : sclose \<alpha> 0 (smono (TVar \<alpha> \<rightarrow> TVar \<alpha>))\<rblot> \<lblot>x : SVar \<gamma>\<^sub>2\<rblot> eprho \<rho>)"
  proof (rule mltyping.EnvGen[OF example_3_3_app])
    show "\<alpha> \<notin> Ftv_ep (\<lblot>f : SVar \<gamma>\<^sub>1\<rblot> \<lblot>x : SVar \<gamma>\<^sub>2\<rblot> eprho \<rho>) \<union> Ftv_ep (\<lblot>x : SVar \<gamma>\<^sub>2\<rblot> eprho \<rho>)"
      using \<alpha>\<gamma> fx by (auto simp: fmlookup_ran'_iff Ball_def split: if_splits)
  qed (use fx in simp_all)
  then show ?thesis
    by simp
qed

text \<open>The two occurrences of \<open>f\<close> in \<open>f f\<close>: rule Var and then rule TypeInst.\<close>

lemma example_3_3_f_inst:
  assumes "valid_ty A"
  shows "\<lblot>f : SFun (SBnd 0) (SBnd 0)\<rblot> \<lblot>x : SVar \<gamma>\<^sub>2\<rblot> eprho \<rho> \<turnstile> Var f : ug (smono (A \<rightarrow> A))"
proof -
  have "\<lblot>f : SFun (SBnd 0) (SBnd 0)\<rblot> \<lblot>x : SVar \<gamma>\<^sub>2\<rblot> eprho \<rho> \<turnstile> Var f : ug (SFun (SBnd 0) (SBnd 0))"
    by (rule mltyping.Var) (use fx pv in \<open>simp_all add: valid_ep_ext\<close>)
  then have "\<lblot>f : SFun (SBnd 0) (SBnd 0)\<rblot> \<lblot>x : SVar \<gamma>\<^sub>2\<rblot> eprho \<rho> \<turnstile> Var f :
      ug (sopen 0 A (SFun (SBnd 0) (SBnd 0)))"
    using assms by (rule mltyping.TypeInst)
  then show ?thesis by simp
qed

lemma example_3_3_ff:
  "\<lblot>f : SFun (SBnd 0) (SBnd 0)\<rblot> \<lblot>x : SVar \<gamma>\<^sub>2\<rblot> eprho \<rho> \<turnstile> App (Var f) (Var f) :
     ug (smono (TVar \<alpha>' \<rightarrow> TVar \<alpha>'))"
proof (rule mltyping.App)
  show "\<lblot>f : SFun (SBnd 0) (SBnd 0)\<rblot> \<lblot>x : SVar \<gamma>\<^sub>2\<rblot> eprho \<rho> \<turnstile> Var f :
      ug (smono ((TVar \<alpha>' \<rightarrow> TVar \<alpha>') \<rightarrow> TVar \<alpha>' \<rightarrow> TVar \<alpha>'))"
    by (rule example_3_3_f_inst) simp
  show "\<lblot>f : SFun (SBnd 0) (SBnd 0)\<rblot> \<lblot>x : SVar \<gamma>\<^sub>2\<rblot> eprho \<rho> \<turnstile> Var f : ug (smono (TVar \<alpha>' \<rightarrow> TVar \<alpha>'))"
    by (rule example_3_3_f_inst) simp
qed

text \<open>\<open>{f : \<gamma>\<^sub>1}{x : \<gamma>\<^sub>2}\<rho> \<turnstile> (f f) \<circ> ((\<lambda>f.id)(\<lambda>x.x)) : \<alpha>' \<rightarrow> \<alpha>'\<close> by rule Comp (note G15).\<close>

theorem example_3_3:
  "\<lblot>f : SVar \<gamma>\<^sub>1\<rblot> \<lblot>x : SVar \<gamma>\<^sub>2\<rblot> eprho \<rho> \<turnstile>
     Comp (App (Var f) (Var f)) (App (Lam f Id) (Lam x (Var x))) : ug (smono (TVar \<alpha>' \<rightarrow> TVar \<alpha>'))"
  by (rule mltyping.Comp[OF example_3_3_envgen example_3_3_ff])

end

subsection \<open>Section 3.4: the let-expression\<close>

text \<open>\<open>let x = N in M \<equiv> M \<circ> ((N/x)\<cdot>id)\<close> is \<open>mlet x N M\<close> (the name \<open>Let\<close> would hide the
  constant \<open>Let\<close> of HOL).  For a context that binds \<open>x\<close>, say
  \<open>{x : \<tau>\<^sub>0}\<Gamma>\<^sub>0\<close>, the typing rule of ML for let-expressions is derived: rule Extn replaces the
  binding of \<open>x\<close> (note G19), and rule Comp takes its premises in the corrected order
  (note G15).\<close>

definition mlet :: "var \<Rightarrow> trm \<Rightarrow> trm \<Rightarrow> trm" where
  "mlet x N M = Comp M (Extn N x Id)"

theorem let_typing:
  assumes "\<lblot>x : \<tau>\<^sub>0\<rblot> \<Gamma>\<^sub>0 \<turnstile> N : ug \<sigma>" and "\<lblot>x : \<sigma>\<rblot> \<Gamma>\<^sub>0 \<turnstile> M : \<E>" and "x |\<notin>| epdom \<Gamma>\<^sub>0"
  shows "\<lblot>x : \<tau>\<^sub>0\<rblot> \<Gamma>\<^sub>0 \<turnstile> mlet x N M : \<E>"
proof -
  have "valid_ep (\<lblot>x : \<tau>\<^sub>0\<rblot> \<Gamma>\<^sub>0)"
    using assms(1) by (rule mltyping_valid_ctx)
  then have "\<lblot>x : \<tau>\<^sub>0\<rblot> \<Gamma>\<^sub>0 \<turnstile> Id : UEnv (\<lblot>x : \<tau>\<^sub>0\<rblot> \<Gamma>\<^sub>0)"
    by (rule mltyping.Id)
  with assms(1,3) have "\<lblot>x : \<tau>\<^sub>0\<rblot> \<Gamma>\<^sub>0 \<turnstile> Extn N x Id : UEnv (\<lblot>x : \<sigma>\<rblot> \<Gamma>\<^sub>0)"
    by (intro mltyping.Extn)
  then show ?thesis
    unfolding mlet_def using assms(2) by (rule mltyping.Comp)
qed

lemmas Section_3_4_let = mlet_def let_typing

subsection \<open>The simple typing of the base session is contained in this system\<close>

text \<open>Formalization only: a typing \<open>E \<turnstile> M : A\<close> of the base session (the simple typing rules of
  part 2 of the previous formalization, which replace bindings as rules Lam and Extn here)
  is a typing with the environment monotype \<open>E\<close> as an environment polytype.\<close>

theorem typing_imp_mltyping: "typing E M A \<Longrightarrow> ep_mono E \<turnstile> M : ug (smono A)"
proof (induction rule: typing.induct)
  case (Var x A E)
  then have "x |\<notin>| edom E" and "valid_env (\<lbrace>x : A\<rbrace> E)"
    by (simp_all add: valid_ext_def)
  then have "\<lblot>x : smono A\<rblot> ep_mono E \<turnstile> Var x : ug (smono A)"
    by (intro mltyping.Var) (simp_all flip: ep_mono_ext)
  then show ?case
    by (simp add: ep_mono_ext)
next
  case (Lam x A E M B C)
  then have "x |\<notin>| edom E" and "valid_ty C"
    by (simp_all add: valid_ext_iff)
  moreover have "\<lblot>x : smono A\<rblot> ep_mono E \<turnstile> M : ug (smono B)"
    using Lam.IH by (simp add: ep_mono_ext)
  ultimately have "\<lblot>x : smono C\<rblot> ep_mono E \<turnstile> Lam x M : ug (smono (A \<rightarrow> B))"
    by (intro mltyping.Lam) simp_all
  then show ?case
    by (simp add: ep_mono_ext)
next
  case (App E M A B N)
  then show ?case by (auto intro: mltyping.App)
next
  case (Id E)
  then show ?case by (simp add: mltyping.Id)
next
  case (Comp E N E' M A)
  then show ?case by (auto intro: mltyping.Comp)
next
  case (Extn E M A N x C E')
  then have "x |\<notin>| edom E'" by (simp add: valid_ext_iff)
  moreover have "ep_mono E \<turnstile> N : UEnv (\<lblot>x : smono C\<rblot> ep_mono E')"
    using Extn.IH(2) by (simp add: ep_mono_ext)
  ultimately have "ep_mono E \<turnstile> Extn M x N : UEnv (\<lblot>x : smono A\<rblot> ep_mono E')"
    using Extn.IH(1) by (intro mltyping.Extn) simp_all
  then show ?case
    by (simp add: ep_mono_ext)
qed

subsection \<open>Derived rules (formalization only)\<close>

text \<open>Formalization only.  Instantiating all indices of a type or of a binding (rules TypeInst
  and EnvInst repeated), closing several type variables (rules TypeGen and EnvGen repeated),
  renaming the indices of a type or of the bindings, and renaming the indices of the
  bindings of the context.  The last two show that the numbering of the indices does not
  matter for \<open>\<turnstile>\<close>.  Fresh general type variables are taken above a finite set of used ones
  (\<open>fresh_tvar\<close>).\<close>

definition fresh_tvar :: "tvar set \<Rightarrow> nat \<Rightarrow> tvar" where
  "fresh_tvar X i = Suc (Max (insert 0 X)) + i"

lemma fresh_tvar_notin: "finite X \<Longrightarrow> fresh_tvar X i \<notin> X"
proof
  assume "finite X" and "fresh_tvar X i \<in> X"
  then have "fresh_tvar X i \<le> Max (insert 0 X)" by simp
  then show False by (simp add: fresh_tvar_def)
qed

lemma inj_fresh_tvar: "inj (fresh_tvar X)"
  by (rule injI) (simp add: fresh_tvar_def)

lemma sclose_map_cong:
  "(\<And>\<beta>. \<beta> \<in> Ftv \<sigma> \<Longrightarrow> g \<beta> = g' \<beta>) \<Longrightarrow> sclose_map g \<sigma> = sclose_map g' \<sigma>"
  and sclose_map_env_cong:
  "(\<And>\<beta>. \<beta> \<in> Ftv_env e \<Longrightarrow> g \<beta> = g' \<beta>) \<Longrightarrow> sclose_map_env g e = sclose_map_env g' e"
proof (induction \<sigma> and e)
  case (SE m \<rho>)
  have "fmmap (sclose_map g) m = fmmap (sclose_map g') m"
  proof (rule fmap.map_cong0)
    fix s
    assume s: "s \<in> fmran' m"
    show "sclose_map g s = sclose_map g' s"
      by (rule SE.IH[OF s]) (use s SE.prems in auto)
  qed
  then show ?case by simp
qed auto

lemma sclose_map_upd:
  "\<alpha> \<notin> dom g \<Longrightarrow> sclose \<alpha> i (sclose_map g \<sigma>) = sclose_map (g(\<alpha> \<mapsto> i)) \<sigma>"
  and sclose_map_env_upd:
  "\<alpha> \<notin> dom g \<Longrightarrow> sclose_map_env [\<alpha> \<mapsto> i] (sclose_map_env g e) = sclose_map_env (g(\<alpha> \<mapsto> i)) e"
proof (induction \<sigma> and e)
  case (SVar \<beta>)
  then show ?case by (auto split: option.split)
next
  case (SE m \<rho>)
  have "fmmap (\<lambda>s. sclose \<alpha> i (sclose_map g s)) m = fmmap (sclose_map (g(\<alpha> \<mapsto> i))) m"
  proof (rule fmap.map_cong0)
    fix s
    assume s: "s \<in> fmran' m"
    show "sclose \<alpha> i (sclose_map g s) = sclose_map (g(\<alpha> \<mapsto> i)) s"
      using SE.IH[OF s] SE.prems by (simp add: fun_upd_def)
  qed
  then show ?case by (simp add: fmap.map_comp o_def fun_upd_def)
qed auto

lemma sclose_map_sinst_rename:
  "(\<And>i. i \<in> sbnd \<sigma> \<Longrightarrow> g (h i) = Some (k i)) \<Longrightarrow> (\<And>\<beta>. \<beta> \<in> Ftv \<sigma> \<Longrightarrow> g \<beta> = None) \<Longrightarrow>
    sclose_map g (smono (sinst (\<lambda>i. TVar (h i)) \<sigma>)) = srename k \<sigma>"
  and sclose_map_env_sinst_rename:
  "(\<And>i. i \<in> sbnd_env e \<Longrightarrow> g (h i) = Some (k i)) \<Longrightarrow> (\<And>\<beta>. \<beta> \<in> Ftv_env e \<Longrightarrow> g \<beta> = None) \<Longrightarrow>
    sclose_map_env g (smono_env (sinst_env (\<lambda>i. TVar (h i)) e)) = srename_env k e"
proof (induction \<sigma> and e)
  case (SE m \<rho>)
  have "fmmap (\<lambda>s. sclose_map g (smono (sinst (\<lambda>i. TVar (h i)) s))) m = fmmap (srename k) m"
  proof (rule fmap.map_cong0)
    fix s
    assume s: "s \<in> fmran' m"
    show "sclose_map g (smono (sinst (\<lambda>i. TVar (h i)) s)) = srename k s"
      by (rule SE.IH[OF s]) (use s SE.prems in auto)
  qed
  then show ?case by (simp add: fmap.map_comp o_def)
qed auto

subsubsection \<open>Instantiating all indices\<close>

lemma mltyping_TypeInst_all:
  assumes "\<Gamma> \<turnstile> M : ug \<sigma>" and "\<And>i. valid_ty (f i)"
  shows "\<Gamma> \<turnstile> M : ug (smono (sinst f \<sigma>))"
  using assms(1)
proof (induction "card (sbnd \<sigma>)" arbitrary: \<sigma>)
  case 0
  then have "sbnd \<sigma> = {}" by simp
  then obtain A where "\<sigma> = smono A" by (auto simp: sbnd_empty_iff)
  with 0 show ?case by simp
next
  case (Suc n)
  then obtain i where i: "i \<in> sbnd \<sigma>"
    by (metis card.empty ex_in_conv nat.distinct(1))
  let ?\<sigma> = "sopen i (f i) \<sigma>"
  have "n = card (sbnd ?\<sigma>)"
    using Suc.hyps(2) i by simp
  moreover have "\<Gamma> \<turnstile> M : ug ?\<sigma>"
    using Suc.prems assms(2) by (rule mltyping.TypeInst)
  ultimately have "\<Gamma> \<turnstile> M : ug (smono (sinst f ?\<sigma>))"
    by (rule Suc.hyps(1))
  then show ?case
    by (simp add: sinst_sopen)
qed

lemma mltyping_EnvInst_bind:
  assumes "\<Gamma> \<turnstile> M : UEnv (\<lblot>x : \<sigma>\<rblot> \<Gamma>')" and "x |\<notin>| epdom \<Gamma>'" and "\<And>i. valid_ty (f i)"
  shows "\<Gamma> \<turnstile> M : UEnv (\<lblot>x : smono (sinst f \<sigma>)\<rblot> \<Gamma>')"
  using assms(1)
proof (induction "card (sbnd \<sigma>)" arbitrary: \<sigma>)
  case 0
  then have "sbnd \<sigma> = {}" by simp
  then obtain A where "\<sigma> = smono A" by (auto simp: sbnd_empty_iff)
  with 0 show ?case by simp
next
  case (Suc n)
  then obtain i where i: "i \<in> sbnd \<sigma>"
    by (metis card.empty ex_in_conv nat.distinct(1))
  let ?\<sigma> = "sopen i (f i) \<sigma>"
  have "n = card (sbnd ?\<sigma>)"
    using Suc.hyps(2) i by simp
  moreover have "\<Gamma> \<turnstile> M : UEnv (\<lblot>x : ?\<sigma>\<rblot> \<Gamma>')"
    using Suc.prems assms(2,3) by (rule mltyping.EnvInst)
  ultimately have "\<Gamma> \<turnstile> M : UEnv (\<lblot>x : smono (sinst f ?\<sigma>)\<rblot> \<Gamma>')"
    by (rule Suc.hyps(1))
  then show ?case
    by (simp add: sinst_sopen)
qed

subsubsection \<open>Closing several type variables\<close>

lemma mltyping_TypeGen_map:
  assumes M: "\<Gamma> \<turnstile> M : ug \<sigma>" and inj: "inj_on g (dom g \<inter> Ftv \<sigma>)"
    and fr: "\<And>\<alpha>. \<alpha> \<in> dom g \<Longrightarrow> \<alpha> \<in> Ftv \<sigma> \<Longrightarrow> \<alpha> \<notin> Ftv_ep \<Gamma>"
    and nb: "\<And>\<alpha> i. \<alpha> \<in> Ftv \<sigma> \<Longrightarrow> g \<alpha> = Some i \<Longrightarrow> i \<notin> sbnd \<sigma>"
  shows "\<Gamma> \<turnstile> M : ug (sclose_map g \<sigma>)"
proof -
  have main: "\<Gamma> \<turnstile> M : ug (sclose_map g' \<sigma>)"
    if "finite D" "dom g' = D" "D \<subseteq> Ftv \<sigma>" "inj_on g' D"
      "\<And>\<alpha> i. g' \<alpha> = Some i \<Longrightarrow> i \<notin> sbnd \<sigma>" "\<And>\<alpha>. \<alpha> \<in> D \<Longrightarrow> \<alpha> \<notin> Ftv_ep \<Gamma>" for D g'
    using that
  proof (induction D arbitrary: g')
    case empty
    then have "sclose_map g' \<sigma> = \<sigma>"
      by (intro sclose_map_idle) auto
    with M show ?case by simp
  next
    case (insert \<alpha> D)
    obtain i where gi: "g' \<alpha> = Some i"
      using insert.prems(1) by auto
    let ?g = "g'(\<alpha> := None)"
    have dom: "dom ?g = D"
      using insert.prems(1) insert.hyps(2) by auto
    have IH: "\<Gamma> \<turnstile> M : ug (sclose_map ?g \<sigma>)"
    proof (rule insert.IH)
      show "inj_on ?g D"
        using insert.prems(3) insert.hyps(2) by (auto simp: inj_on_def)
    qed (use dom insert.prems insert.hyps in \<open>auto split: if_splits\<close>)
    have "i \<notin> sbnd (sclose_map ?g \<sigma>)"
    proof
      assume "i \<in> sbnd (sclose_map ?g \<sigma>)"
      then consider "i \<in> sbnd \<sigma>" | \<beta> where "\<beta> \<in> Ftv \<sigma>" "?g \<beta> = Some i"
        by (auto simp: sbnd_sclose_map)
      then show False
      proof cases
        case 1
        with insert.prems(4) gi show False by blast
      next
        case (2 \<beta>)
        then have "\<beta> \<noteq> \<alpha>" "g' \<beta> = Some i" "\<beta> \<in> D"
          using dom by (auto split: if_splits)
        with gi insert.prems(3) insert.hyps(2) show False
          by (auto simp: inj_on_def)
      qed
    qed
    moreover have "\<alpha> \<notin> Ftv_ep \<Gamma>"
      using insert.prems(5) by simp
    ultimately have "\<Gamma> \<turnstile> M : ug (sclose \<alpha> i (sclose_map ?g \<sigma>))"
      using IH by (intro mltyping.TypeGen)
    moreover have "sclose \<alpha> i (sclose_map ?g \<sigma>) = sclose_map g' \<sigma>"
    proof -
      have "\<alpha> \<notin> dom ?g" by simp
      then have "sclose \<alpha> i (sclose_map ?g \<sigma>) = sclose_map (?g(\<alpha> \<mapsto> i)) \<sigma>"
        by (rule sclose_map_upd)
      also have "?g(\<alpha> \<mapsto> i) = g'"
        using gi by auto
      finally show ?thesis .
    qed
    ultimately show ?case by simp
  qed
  let ?g = "g |` Ftv \<sigma>"
  have "sclose_map g \<sigma> = sclose_map ?g \<sigma>"
    by (rule sclose_map_cong) simp
  moreover have "\<Gamma> \<turnstile> M : ug (sclose_map ?g \<sigma>)"
  proof (rule main)
    show "finite (dom g \<inter> Ftv \<sigma>)" by simp
    show "dom ?g = dom g \<inter> Ftv \<sigma>" by auto
    show "inj_on ?g (dom g \<inter> Ftv \<sigma>)"
      using inj by (auto simp: inj_on_def restrict_map_def)
  qed (use fr nb in \<open>auto simp: restrict_map_def split: if_splits\<close>)
  ultimately show ?thesis by simp
qed

lemma mltyping_EnvGen_map:
  assumes M: "\<Gamma> \<turnstile> M : UEnv (\<lblot>x : \<sigma>\<rblot> \<Gamma>')" and x: "x |\<notin>| epdom \<Gamma>'"
    and inj: "inj_on g (dom g \<inter> Ftv \<sigma>)"
    and fr: "\<And>\<alpha>. \<alpha> \<in> dom g \<Longrightarrow> \<alpha> \<in> Ftv \<sigma> \<Longrightarrow> \<alpha> \<notin> Ftv_ep \<Gamma> \<union> Ftv_ep \<Gamma>'"
    and nb: "\<And>\<alpha> i. \<alpha> \<in> Ftv \<sigma> \<Longrightarrow> g \<alpha> = Some i \<Longrightarrow> i \<notin> sbnd \<sigma>"
  shows "\<Gamma> \<turnstile> M : UEnv (\<lblot>x : sclose_map g \<sigma>\<rblot> \<Gamma>')"
proof -
  have main: "\<Gamma> \<turnstile> M : UEnv (\<lblot>x : sclose_map g' \<sigma>\<rblot> \<Gamma>')"
    if "finite D" "dom g' = D" "D \<subseteq> Ftv \<sigma>" "inj_on g' D"
      "\<And>\<alpha> i. g' \<alpha> = Some i \<Longrightarrow> i \<notin> sbnd \<sigma>" "\<And>\<alpha>. \<alpha> \<in> D \<Longrightarrow> \<alpha> \<notin> Ftv_ep \<Gamma> \<union> Ftv_ep \<Gamma>'" for D g'
    using that
  proof (induction D arbitrary: g')
    case empty
    then have "sclose_map g' \<sigma> = \<sigma>"
      by (intro sclose_map_idle) auto
    with M show ?case by simp
  next
    case (insert \<alpha> D)
    obtain i where gi: "g' \<alpha> = Some i"
      using insert.prems(1) by auto
    let ?g = "g'(\<alpha> := None)"
    have dom: "dom ?g = D"
      using insert.prems(1) insert.hyps(2) by auto
    have IH: "\<Gamma> \<turnstile> M : UEnv (\<lblot>x : sclose_map ?g \<sigma>\<rblot> \<Gamma>')"
    proof (rule insert.IH)
      show "inj_on ?g D"
        using insert.prems(3) insert.hyps(2) by (auto simp: inj_on_def)
    qed (use dom insert.prems insert.hyps in \<open>auto split: if_splits\<close>)
    have "i \<notin> sbnd (sclose_map ?g \<sigma>)"
    proof
      assume "i \<in> sbnd (sclose_map ?g \<sigma>)"
      then consider "i \<in> sbnd \<sigma>" | \<beta> where "\<beta> \<in> Ftv \<sigma>" "?g \<beta> = Some i"
        by (auto simp: sbnd_sclose_map)
      then show False
      proof cases
        case 1
        with insert.prems(4) gi show False by blast
      next
        case (2 \<beta>)
        then have "\<beta> \<noteq> \<alpha>" "g' \<beta> = Some i" "\<beta> \<in> D"
          using dom by (auto split: if_splits)
        with gi insert.prems(3) insert.hyps(2) show False
          by (auto simp: inj_on_def)
      qed
    qed
    moreover have "\<alpha> \<notin> Ftv_ep \<Gamma> \<union> Ftv_ep \<Gamma>'"
      using insert.prems(5) by simp
    ultimately have "\<Gamma> \<turnstile> M : UEnv (\<lblot>x : sclose \<alpha> i (sclose_map ?g \<sigma>)\<rblot> \<Gamma>')"
      using IH x by (intro mltyping.EnvGen)
    moreover have "sclose \<alpha> i (sclose_map ?g \<sigma>) = sclose_map g' \<sigma>"
    proof -
      have "\<alpha> \<notin> dom ?g" by simp
      then have "sclose \<alpha> i (sclose_map ?g \<sigma>) = sclose_map (?g(\<alpha> \<mapsto> i)) \<sigma>"
        by (rule sclose_map_upd)
      also have "?g(\<alpha> \<mapsto> i) = g'"
        using gi by auto
      finally show ?thesis .
    qed
    ultimately show ?case by simp
  qed
  let ?g = "g |` Ftv \<sigma>"
  have "sclose_map g \<sigma> = sclose_map ?g \<sigma>"
    by (rule sclose_map_cong) simp
  moreover have "\<Gamma> \<turnstile> M : UEnv (\<lblot>x : sclose_map ?g \<sigma>\<rblot> \<Gamma>')"
  proof (rule main)
    show "finite (dom g \<inter> Ftv \<sigma>)" by simp
    show "dom ?g = dom g \<inter> Ftv \<sigma>" by auto
    show "inj_on ?g (dom g \<inter> Ftv \<sigma>)"
      using inj by (auto simp: inj_on_def restrict_map_def)
  qed (use fr nb in \<open>auto simp: restrict_map_def split: if_splits\<close>)
  ultimately show ?thesis by simp
qed


subsubsection \<open>All bindings of an environment polytype\<close>

lemma all_fmlookup_map_keys_iff [simp]:
  "(\<forall>x s. (\<exists>z. fmlookup m x = Some z \<and> f x z = s) \<longrightarrow> P s) \<longleftrightarrow> (\<forall>x z. fmlookup m x = Some z \<longrightarrow> P (f x z))"
  by blast

lemma fmmap_keys_fmupd': "fmmap_keys f (fmupd x v m) = fmupd x (f x v) (fmmap_keys f m)"
  by (rule fmap_ext) simp

lemma ep_split_lookup: "fmlookup m k = Some \<sigma> \<Longrightarrow> EP m \<rho> = \<lblot>k : \<sigma>\<rblot> (EP (fmdrop k m) \<rho>)"
  by (simp, rule fmap_ext) auto

lemma ep_upd_drop: "\<lblot>k : \<tau>\<rblot> (EP (fmdrop k m) \<rho>) = EP (fmupd k \<tau> m) \<rho>"
  by (simp, rule fmap_ext) simp

lemma mltyping_EnvInst_all:
  assumes M: "\<Gamma> \<turnstile> M : UEnv (EP m \<rho>)" and f: "\<And>x i. valid_ty (fs x i)"
  shows "\<Gamma> \<turnstile> M : UEnv (EP (fmmap_keys (\<lambda>x \<sigma>. smono (sinst (fs x) \<sigma>)) m) \<rho>)"
proof -
  define F where "F K = fmmap_keys (\<lambda>x \<sigma>. if x \<in> K then smono (sinst (fs x) \<sigma>) else \<sigma>) m" for K
  have step: "\<Gamma> \<turnstile> M : UEnv (EP (F K) \<rho>)" if "finite K" for K
    using that
  proof (induction K)
    case empty
    have "F {} = m"
      by (rule fmap_ext) (simp add: F_def option.map_ident)
    with M show ?case by simp
  next
    case (insert k K)
    show ?case
    proof (cases "fmlookup m k")
      case None
      have "F (insert k K) = F K"
      proof (rule fmap_ext)
        fix x
        show "fmlookup (F (insert k K)) x = fmlookup (F K) x"
          using None by (cases "x = k") (auto simp: F_def)
      qed
      with insert.IH show ?thesis by simp
    next
      case (Some \<sigma>)
      have lk: "fmlookup (F K) k = Some \<sigma>"
        using Some insert.hyps(2) by (simp add: F_def)
      have "\<Gamma> \<turnstile> M : UEnv (\<lblot>k : \<sigma>\<rblot> (EP (fmdrop k (F K)) \<rho>))"
        using insert.IH ep_split_lookup[OF lk] by simp
      then have "\<Gamma> \<turnstile> M : UEnv (\<lblot>k : smono (sinst (fs k) \<sigma>)\<rblot> (EP (fmdrop k (F K)) \<rho>))"
        by (rule mltyping_EnvInst_bind) (simp_all add: f)
      moreover have "\<lblot>k : smono (sinst (fs k) \<sigma>)\<rblot> (EP (fmdrop k (F K)) \<rho>) = EP (F (insert k K)) \<rho>"
        unfolding ep_upd_drop by (simp, rule fmap_ext) (use Some in \<open>auto simp: F_def\<close>)
      ultimately show ?thesis by simp
    qed
  qed
  have "F (fset (fmdom m)) = fmmap_keys (\<lambda>x \<sigma>. smono (sinst (fs x) \<sigma>)) m"
  proof (rule fmap_ext)
    fix x
    show "fmlookup (F (fset (fmdom m))) x = fmlookup (fmmap_keys (\<lambda>x \<sigma>. smono (sinst (fs x) \<sigma>)) m) x"
      by (cases "fmlookup m x") (auto simp: F_def fmlookup_dom_iff)
  qed
  with step[of "fset (fmdom m)"] show ?thesis by simp
qed

lemma mltyping_EnvGen_all:
  assumes M: "\<Gamma> \<turnstile> M : UEnv (EP m \<rho>)"
    and inj: "\<And>x \<sigma>. fmlookup m x = Some \<sigma> \<Longrightarrow> inj_on (gs x) (dom (gs x) \<inter> Ftv \<sigma>)"
    and fr: "\<And>x \<sigma> \<alpha>. fmlookup m x = Some \<sigma> \<Longrightarrow> \<alpha> \<in> dom (gs x) \<Longrightarrow> \<alpha> \<in> Ftv \<sigma> \<Longrightarrow>
      \<alpha> \<notin> Ftv_ep \<Gamma> \<and> (\<forall>y \<tau>. y \<noteq> x \<longrightarrow> fmlookup m y = Some \<tau> \<longrightarrow> \<alpha> \<notin> Ftv \<tau>)"
    and nb: "\<And>x \<sigma> \<alpha> i. fmlookup m x = Some \<sigma> \<Longrightarrow> \<alpha> \<in> Ftv \<sigma> \<Longrightarrow> gs x \<alpha> = Some i \<Longrightarrow> i \<notin> sbnd \<sigma>"
  shows "\<Gamma> \<turnstile> M : UEnv (EP (fmmap_keys (\<lambda>x \<sigma>. sclose_map (gs x) \<sigma>) m) \<rho>)"
proof -
  define F where "F K = fmmap_keys (\<lambda>x \<sigma>. if x \<in> K then sclose_map (gs x) \<sigma> else \<sigma>) m" for K
  have Ftv_F: "Ftv \<tau>' \<subseteq> Ftv \<tau>" if "fmlookup (F K) y = Some \<tau>'" "fmlookup m y = Some \<tau>" for K y \<tau> \<tau>'
    using that by (auto simp: F_def split: if_splits)
  have step: "\<Gamma> \<turnstile> M : UEnv (EP (F K) \<rho>)" if "finite K" for K
    using that
  proof (induction K)
    case empty
    have "F {} = m"
      by (rule fmap_ext) (simp add: F_def option.map_ident)
    with M show ?case by simp
  next
    case (insert k K)
    show ?case
    proof (cases "fmlookup m k")
      case None
      have "F (insert k K) = F K"
      proof (rule fmap_ext)
        fix x
        show "fmlookup (F (insert k K)) x = fmlookup (F K) x"
          using None by (cases "x = k") (auto simp: F_def)
      qed
      with insert.IH show ?thesis by simp
    next
      case (Some \<sigma>)
      have lk: "fmlookup (F K) k = Some \<sigma>"
        using Some insert.hyps(2) by (simp add: F_def)
      have "\<Gamma> \<turnstile> M : UEnv (\<lblot>k : \<sigma>\<rblot> (EP (fmdrop k (F K)) \<rho>))"
        using insert.IH ep_split_lookup[OF lk] by simp
      then have "\<Gamma> \<turnstile> M : UEnv (\<lblot>k : sclose_map (gs k) \<sigma>\<rblot> (EP (fmdrop k (F K)) \<rho>))"
      proof (rule mltyping_EnvGen_map)
        show "inj_on (gs k) (dom (gs k) \<inter> Ftv \<sigma>)"
          using Some by (rule inj)
        show "\<alpha> \<notin> Ftv_ep \<Gamma> \<union> Ftv_ep (EP (fmdrop k (F K)) \<rho>)"
          if "\<alpha> \<in> dom (gs k)" "\<alpha> \<in> Ftv \<sigma>" for \<alpha>
        proof -
          have "\<alpha> \<notin> Ftv_ep \<Gamma>" and other: "\<And>y \<tau>. y \<noteq> k \<Longrightarrow> fmlookup m y = Some \<tau> \<Longrightarrow> \<alpha> \<notin> Ftv \<tau>"
            using fr[OF Some that] by blast+
          moreover have "\<alpha> \<notin> Ftv_ep (EP (fmdrop k (F K)) \<rho>)"
          proof
            assume "\<alpha> \<in> Ftv_ep (EP (fmdrop k (F K)) \<rho>)"
            then obtain y \<tau>' where y: "y \<noteq> k" "fmlookup (F K) y = Some \<tau>'" "\<alpha> \<in> Ftv \<tau>'"
              by (auto simp: fmlookup_ran'_iff split: if_splits)
            then obtain \<tau> where \<tau>: "fmlookup m y = Some \<tau>"
              by (auto simp: F_def)
            with y Ftv_F[OF y(2) \<tau>] other show False by blast
          qed
          ultimately show ?thesis by blast
        qed
        show "i \<notin> sbnd \<sigma>" if "\<alpha> \<in> Ftv \<sigma>" "gs k \<alpha> = Some i" for \<alpha> i
          using nb[OF Some that] .
      qed simp
      moreover have "\<lblot>k : sclose_map (gs k) \<sigma>\<rblot> (EP (fmdrop k (F K)) \<rho>) = EP (F (insert k K)) \<rho>"
        unfolding ep_upd_drop by (simp, rule fmap_ext) (use Some in \<open>auto simp: F_def\<close>)
      ultimately show ?thesis by simp
    qed
  qed
  have "F (fset (fmdom m)) = fmmap_keys (\<lambda>x \<sigma>. sclose_map (gs x) \<sigma>) m"
  proof (rule fmap_ext)
    fix x
    show "fmlookup (F (fset (fmdom m))) x = fmlookup (fmmap_keys (\<lambda>x \<sigma>. sclose_map (gs x) \<sigma>) m) x"
      by (cases "fmlookup m x") (auto simp: F_def fmlookup_dom_iff)
  qed
  with step[of "fset (fmdom m)"] show ?thesis by simp
qed

subsubsection \<open>Renaming the indices of a type\<close>

lemma Ftv_smono_sinst: "Ftv (smono (sinst f \<tau>)) \<subseteq> Ftv \<tau> \<union> (\<Union>i \<in> sbnd \<tau>. Ftv (smono (f i)))"
  and Ftv_env_smono_sinst:
    "Ftv_env (smono_env (sinst_env f e)) \<subseteq> Ftv_env e \<union> (\<Union>i \<in> sbnd_env e. Ftv (smono (f i)))"
proof (induction \<tau> and e)
  case (SE m \<rho>)
  show ?case
  proof
    fix \<beta>
    assume "\<beta> \<in> Ftv_env (smono_env (sinst_env f (SE m \<rho>)))"
    then obtain x s where s: "fmlookup m x = Some s" and b: "\<beta> \<in> Ftv (smono (sinst f s))"
      by (auto simp: Ftv_env_smono Ftv_smono ftv_env_iff)
    have sr: "s \<in> fmran' m"
      using s by (rule fmran'I)
    with b SE.IH[OF sr] show "\<beta> \<in> Ftv_env (SE m \<rho>) \<union> (\<Union>i \<in> sbnd_env (SE m \<rho>). Ftv (smono (f i)))"
      by auto
  qed
qed (auto simp: Ftv_smono)

lemma Ftv_sinst_fresh: "Ftv (smono (sinst (\<lambda>i. TVar (h i)) \<tau>)) \<subseteq> Ftv \<tau> \<union> h ` sbnd \<tau>"
  using Ftv_smono_sinst[of "\<lambda>i. TVar (h i)" \<tau>] by (auto simp: Ftv_smono)

lemma mltyping_srename:
  assumes M: "\<Gamma> \<turnstile> M : ug \<sigma>" and inj: "inj_on k (sbnd \<sigma>)"
  shows "\<Gamma> \<turnstile> M : ug (srename k \<sigma>)"
proof -
  define X where "X = Ftv \<sigma> \<union> Ftv_ep \<Gamma>"
  define h where "h = fresh_tvar X"
  define g where "g \<beta> = (if \<beta> \<in> range h then Some (k (inv h \<beta>)) else None)" for \<beta>
  have hX: "h i \<notin> X" for i
    unfolding h_def by (rule fresh_tvar_notin) (simp add: X_def)
  have injh: "inj h"
    by (simp add: h_def inj_fresh_tvar)
  have ghi: "g (h i) = Some (k i)" for i
    using injh by (simp add: g_def)
  have A: "\<Gamma> \<turnstile> M : ug (smono (sinst (\<lambda>i. TVar (h i)) \<sigma>))"
    using M by (rule mltyping_TypeInst_all) simp
  have Ftv_A: "Ftv (smono (sinst (\<lambda>i. TVar (h i)) \<sigma>)) \<subseteq> Ftv \<sigma> \<union> h ` sbnd \<sigma>"
    by (rule Ftv_sinst_fresh)
  have "\<Gamma> \<turnstile> M : ug (sclose_map g (smono (sinst (\<lambda>i. TVar (h i)) \<sigma>)))"
    using A
  proof (rule mltyping_TypeGen_map)
    show "inj_on g (dom g \<inter> Ftv (smono (sinst (\<lambda>i. TVar (h i)) \<sigma>)))"
    proof (rule inj_onI)
      fix \<beta>\<^sub>1 \<beta>\<^sub>2
      assume b1: "\<beta>\<^sub>1 \<in> dom g \<inter> Ftv (smono (sinst (\<lambda>i. TVar (h i)) \<sigma>))"
        and b2: "\<beta>\<^sub>2 \<in> dom g \<inter> Ftv (smono (sinst (\<lambda>i. TVar (h i)) \<sigma>))" and eq: "g \<beta>\<^sub>1 = g \<beta>\<^sub>2"
      have "\<beta> \<in> h ` sbnd \<sigma>" if "\<beta> \<in> dom g \<inter> Ftv (smono (sinst (\<lambda>i. TVar (h i)) \<sigma>))" for \<beta>
      proof -
        from that have "\<beta> \<in> range h" by (auto simp: g_def split: if_splits)
        moreover from that Ftv_A have "\<beta> \<in> Ftv \<sigma> \<union> h ` sbnd \<sigma>" by blast
        ultimately show ?thesis using hX by (auto simp: X_def)
      qed
      with b1 b2 obtain i\<^sub>1 i\<^sub>2 where "i\<^sub>1 \<in> sbnd \<sigma>" "\<beta>\<^sub>1 = h i\<^sub>1" "i\<^sub>2 \<in> sbnd \<sigma>" "\<beta>\<^sub>2 = h i\<^sub>2"
        by blast
      with eq ghi inj show "\<beta>\<^sub>1 = \<beta>\<^sub>2"
        by (auto dest: inj_onD)
    qed
    show "\<alpha> \<notin> Ftv_ep \<Gamma>" if "\<alpha> \<in> dom g" for \<alpha>
      using that hX by (auto simp: g_def X_def split: if_splits)
  qed simp
  moreover have "sclose_map g (smono (sinst (\<lambda>i. TVar (h i)) \<sigma>)) = srename k \<sigma>"
  proof (rule sclose_map_sinst_rename)
    show "g \<beta> = None" if "\<beta> \<in> Ftv \<sigma>" for \<beta>
      using that hX by (auto simp: g_def X_def)
  qed (rule ghi)
  ultimately show ?thesis by simp
qed

subsubsection \<open>Renaming the indices of the bindings\<close>

text \<open>\<open>ep_rename ks \<Gamma>\<close> renames the indices of the binding of \<open>x\<close> in \<open>\<Gamma>\<close> by \<open>ks x\<close>.\<close>

definition ep_rename :: "(var \<Rightarrow> nat \<Rightarrow> nat) \<Rightarrow> envpoly \<Rightarrow> envpoly" where
  "ep_rename ks \<Gamma> = EP (fmmap_keys (\<lambda>x \<sigma>. srename (ks x) \<sigma>) (epbinds \<Gamma>)) (eprow \<Gamma>)"

lemma ep_rename_EP: "ep_rename ks (EP m \<rho>) = EP (fmmap_keys (\<lambda>x \<sigma>. srename (ks x) \<sigma>) m) \<rho>"
  by (simp add: ep_rename_def)

lemma epdom_ep_rename [simp]: "epdom (ep_rename ks \<Gamma>) = epdom \<Gamma>"
  and eprow_ep_rename [simp]: "eprow (ep_rename ks \<Gamma>) = eprow \<Gamma>"
  and eplookup_ep_rename: "eplookup (ep_rename ks \<Gamma>) x = map_option (srename (ks x)) (eplookup \<Gamma> x)"
  by (cases \<Gamma>; simp add: ep_rename_def)+

lemma ep_rename_ext: "ep_rename ks (\<lblot>x : \<sigma>\<rblot> \<Gamma>) = \<lblot>x : srename (ks x) \<sigma>\<rblot> (ep_rename ks \<Gamma>)"
  by (cases \<Gamma>) (simp add: ep_rename_def fmmap_keys_fmupd')

lemma Ftv_ep_rename [simp]: "Ftv_ep (ep_rename ks \<Gamma>) = Ftv_ep \<Gamma>"
proof (cases \<Gamma>)
  case (EP m \<rho>)
  have "\<alpha> \<in> Ftv_ep (ep_rename ks \<Gamma>) \<longleftrightarrow> \<alpha> \<in> Ftv_ep \<Gamma>" for \<alpha>
  proof
    assume "\<alpha> \<in> Ftv_ep (ep_rename ks \<Gamma>)"
    then obtain x s where "fmlookup m x = Some s" "\<alpha> \<in> Ftv s"
      using EP by (auto simp: ep_rename_def fmlookup_ran'_iff)
    then show "\<alpha> \<in> Ftv_ep \<Gamma>"
      using EP by (auto intro: fmran'I)
  next
    assume "\<alpha> \<in> Ftv_ep \<Gamma>"
    then obtain x s where "fmlookup m x = Some s" "\<alpha> \<in> Ftv s"
      using EP by (auto simp: fmlookup_ran'_iff)
    then have lk: "fmlookup (fmmap_keys (\<lambda>x \<sigma>. srename (ks x) \<sigma>) m) x = Some (srename (ks x) s)"
      and a: "\<alpha> \<in> Ftv (srename (ks x) s)"
      by simp_all
    from lk have "srename (ks x) s \<in> fmran' (fmmap_keys (\<lambda>x \<sigma>. srename (ks x) \<sigma>) m)"
      by (rule fmran'I)
    with a show "\<alpha> \<in> Ftv_ep (ep_rename ks \<Gamma>)"
      using EP unfolding ep_rename_def by (simp only: epbinds.simps eprow.simps Ftv_ep_EP) blast
  qed
  then show ?thesis by blast
qed

lemma valid_ep_rename [simp]: "valid_ep (ep_rename ks \<Gamma>) \<longleftrightarrow> valid_ep \<Gamma>"
  by (cases \<Gamma>) (auto simp: ep_rename_def)

lemma ep_rename_idle:
  assumes "\<And>x \<sigma> i. eplookup \<Gamma> x = Some \<sigma> \<Longrightarrow> i \<in> sbnd \<sigma> \<Longrightarrow> ks x i = i"
  shows "ep_rename ks \<Gamma> = \<Gamma>"
proof (rule ep_eqI)
  fix x
  show "eplookup (ep_rename ks \<Gamma>) x = eplookup \<Gamma> x"
  proof (cases "eplookup \<Gamma> x")
    case (Some \<sigma>)
    have "srename (ks x) \<sigma> = srename (\<lambda>i. i) \<sigma>"
      using assms[OF Some] by (rule srename_cong)
    with Some show ?thesis by (simp add: eplookup_ep_rename)
  qed (simp add: eplookup_ep_rename)
qed simp

lemma ep_rename_inv:
  assumes "\<And>x \<sigma>. eplookup \<Gamma> x = Some \<sigma> \<Longrightarrow> inj_on (ks x) (sbnd \<sigma>)"
  shows "ep_rename (\<lambda>x. inv_into (sbnd (the (eplookup \<Gamma> x))) (ks x)) (ep_rename ks \<Gamma>) = \<Gamma>"
proof (rule ep_eqI)
  fix x
  show "eplookup (ep_rename (\<lambda>x. inv_into (sbnd (the (eplookup \<Gamma> x))) (ks x)) (ep_rename ks \<Gamma>)) x =
      eplookup \<Gamma> x"
    using assms by (cases "eplookup \<Gamma> x") (auto simp: eplookup_ep_rename srename_inv)
qed simp

lemma mltyping_ep_rename_ty:
  assumes M: "\<Gamma> \<turnstile> M : UEnv \<Gamma>'" and inj: "\<And>x \<sigma>. eplookup \<Gamma>' x = Some \<sigma> \<Longrightarrow> inj_on (ks x) (sbnd \<sigma>)"
  shows "\<Gamma> \<turnstile> M : UEnv (ep_rename ks \<Gamma>')"
proof (cases \<Gamma>')
  case (EP m \<rho>)
  define X where "X = Ftv_ep \<Gamma> \<union> Ftv_ep \<Gamma>'"
  define h where "h x i = fresh_tvar X (prod_encode (x, i))" for x i
  define gs where "gs x \<beta> = (if \<beta> \<in> range (h x) then Some (ks x (inv (h x) \<beta>)) else None)" for x \<beta>
  have finX: "finite X" by (simp add: X_def)
  have hX: "h x i \<notin> X" for x i
    using finX by (simp add: h_def fresh_tvar_notin)
  have h_inj: "h x i = h y j \<longleftrightarrow> x = y \<and> i = j" for x y i j
  proof
    assume "h x i = h y j"
    then have "prod_encode (x, i) = prod_encode (y, j)"
      using inj_fresh_tvar[of X] by (simp add: h_def inj_eq)
    then show "x = y \<and> i = j"
      by simp
  qed simp
  have inj_hx: "inj (h x)" for x
    by (rule injI) (simp add: h_inj)
  have ghi: "gs x (h x i) = Some (ks x i)" for x i
    using inj_hx by (simp add: gs_def)
  have Ftv_inst: "Ftv (smono (sinst (\<lambda>i. TVar (h x i)) \<sigma>)) \<subseteq> Ftv \<sigma> \<union> h x ` sbnd \<sigma>" for x \<sigma>
    by (rule Ftv_sinst_fresh)
  let ?m = "fmmap_keys (\<lambda>x \<sigma>. smono (sinst (\<lambda>i. TVar (h x i)) \<sigma>)) m"
  have step1: "\<Gamma> \<turnstile> M : UEnv (EP ?m \<rho>)"
    using M EP by (intro mltyping_EnvInst_all) simp_all
  have step2: "\<Gamma> \<turnstile> M : UEnv (EP (fmmap_keys (\<lambda>x \<sigma>. sclose_map (gs x) \<sigma>) ?m) \<rho>)"
    using step1
  proof (rule mltyping_EnvGen_all)
    fix x A
    assume A: "fmlookup ?m x = Some A"
    then obtain \<sigma> where \<sigma>: "fmlookup m x = Some \<sigma>" and A_def: "A = smono (sinst (\<lambda>i. TVar (h x i)) \<sigma>)"
      by auto
    have dom_A: "\<beta> \<in> h x ` sbnd \<sigma>" if "\<beta> \<in> dom (gs x)" "\<beta> \<in> Ftv A" for \<beta>
    proof -
      from that have "\<beta> \<in> range (h x)" by (auto simp: gs_def split: if_splits)
      moreover have "\<beta> \<in> Ftv \<sigma> \<union> h x ` sbnd \<sigma>"
        using that(2) Ftv_inst A_def by blast
      moreover have "Ftv \<sigma> \<subseteq> X"
        using Ftv_ep_lookup[of \<Gamma>' x \<sigma>] EP \<sigma> by (auto simp: X_def)
      ultimately show ?thesis using hX by blast
    qed
    show "inj_on (gs x) (dom (gs x) \<inter> Ftv A)"
    proof (rule inj_onI)
      fix \<beta>\<^sub>1 \<beta>\<^sub>2
      assume "\<beta>\<^sub>1 \<in> dom (gs x) \<inter> Ftv A" "\<beta>\<^sub>2 \<in> dom (gs x) \<inter> Ftv A" and eq: "gs x \<beta>\<^sub>1 = gs x \<beta>\<^sub>2"
      then obtain i\<^sub>1 i\<^sub>2 where "i\<^sub>1 \<in> sbnd \<sigma>" "\<beta>\<^sub>1 = h x i\<^sub>1" "i\<^sub>2 \<in> sbnd \<sigma>" "\<beta>\<^sub>2 = h x i\<^sub>2"
        using dom_A by blast
      moreover have "inj_on (ks x) (sbnd \<sigma>)"
        using inj EP \<sigma> by simp
      ultimately show "\<beta>\<^sub>1 = \<beta>\<^sub>2"
        using eq ghi by (auto dest: inj_onD)
    qed
    show "\<alpha> \<notin> Ftv_ep \<Gamma> \<and> (\<forall>y \<tau>. y \<noteq> x \<longrightarrow> fmlookup ?m y = Some \<tau> \<longrightarrow> \<alpha> \<notin> Ftv \<tau>)"
      if a1: "\<alpha> \<in> dom (gs x)" and a2: "\<alpha> \<in> Ftv A" for \<alpha>
    proof -
      have "\<alpha> \<in> h x ` sbnd \<sigma>"
        using dom_A[OF a1 a2] .
      then obtain i where i: "i \<in> sbnd \<sigma>" "\<alpha> = h x i"
        by blast
      have "\<alpha> \<notin> Ftv_ep \<Gamma>"
        using hX i by (auto simp: X_def)
      moreover have "\<alpha> \<notin> Ftv \<tau>" if yx: "y \<noteq> x" and yl: "fmlookup ?m y = Some \<tau>" for y \<tau>
      proof
        assume a: "\<alpha> \<in> Ftv \<tau>"
        from yl obtain \<tau>\<^sub>0 where \<tau>\<^sub>0: "fmlookup m y = Some \<tau>\<^sub>0" "\<tau> = smono (sinst (\<lambda>i. TVar (h y i)) \<tau>\<^sub>0)"
          by auto
        have FX: "Ftv \<tau>\<^sub>0 \<subseteq> X"
          using Ftv_ep_lookup[of \<Gamma>' y \<tau>\<^sub>0] EP \<tau>\<^sub>0 by (auto simp: X_def)
        from a \<tau>\<^sub>0(2) have "\<alpha> \<in> Ftv (smono (sinst (\<lambda>i. TVar (h y i)) \<tau>\<^sub>0))"
          by (simp only:)
        with Ftv_inst[of y \<tau>\<^sub>0] have "\<alpha> \<in> Ftv \<tau>\<^sub>0 \<union> h y ` sbnd \<tau>\<^sub>0"
          by (rule subsetD)
        then have "\<alpha> \<in> Ftv \<tau>\<^sub>0 \<or> \<alpha> \<in> h y ` sbnd \<tau>\<^sub>0"
          by (simp only: Un_iff)
        then show False
        proof
          assume "\<alpha> \<in> Ftv \<tau>\<^sub>0"
          with FX i(2) hX[of x i] show False by blast
        next
          assume "\<alpha> \<in> h y ` sbnd \<tau>\<^sub>0"
          then obtain j where "\<alpha> = h y j" by blast
          with i(2) have "h x i = h y j" by simp
          with yx show False by (simp add: h_inj)
        qed
      qed
      ultimately show ?thesis by blast
    qed
    show "i \<notin> sbnd A" if "\<alpha> \<in> Ftv A" "gs x \<alpha> = Some i" for \<alpha> i
      using A_def by simp
  qed
  moreover have "fmmap_keys (\<lambda>x \<sigma>. sclose_map (gs x) \<sigma>) ?m = fmmap_keys (\<lambda>x \<sigma>. srename (ks x) \<sigma>) m"
  proof (rule fmap_ext)
    fix x
    show "fmlookup (fmmap_keys (\<lambda>x \<sigma>. sclose_map (gs x) \<sigma>) ?m) x =
        fmlookup (fmmap_keys (\<lambda>x \<sigma>. srename (ks x) \<sigma>) m) x"
    proof (cases "fmlookup m x")
      case (Some \<sigma>)
      have FX: "Ftv \<sigma> \<subseteq> X"
        using Ftv_ep_lookup[of \<Gamma>' x \<sigma>] EP Some by (auto simp: X_def)
      have "sclose_map (gs x) (smono (sinst (\<lambda>i. TVar (h x i)) \<sigma>)) = srename (ks x) \<sigma>"
      proof (rule sclose_map_sinst_rename)
        show "gs x (h x i) = Some (ks x i)" for i
          by (rule ghi)
        show "gs x \<beta> = None" if "\<beta> \<in> Ftv \<sigma>" for \<beta>
          using that FX hX by (auto simp: gs_def)
      qed
      with Some show ?thesis by simp
    qed simp
  qed
  ultimately show ?thesis
    using EP by (simp add: ep_rename_EP)
qed

subsubsection \<open>Renaming the indices of the context\<close>

theorem mltyping_ctx_rename:
  assumes "\<Gamma> \<turnstile> M : \<E>" and "\<And>x \<sigma>. eplookup \<Gamma> x = Some \<sigma> \<Longrightarrow> inj_on (ks x) (sbnd \<sigma>)"
  shows "ep_rename ks \<Gamma> \<turnstile> M : \<E>"
  using assms
proof (induction arbitrary: ks rule: mltyping.induct)
  case (Var x \<Gamma> \<sigma>)
  have inj: "inj_on (ks x) (sbnd \<sigma>)"
    using Var.prems by simp
  have "\<lblot>x : srename (ks x) \<sigma>\<rblot> ep_rename ks \<Gamma> \<turnstile> Var x : ug (srename (ks x) \<sigma>)"
    using Var.hyps by (intro mltyping.Var) (simp_all flip: ep_rename_ext)
  then have "\<lblot>x : srename (ks x) \<sigma>\<rblot> ep_rename ks \<Gamma> \<turnstile> Var x :
      ug (srename (inv_into (sbnd \<sigma>) (ks x)) (srename (ks x) \<sigma>))"
    by (rule mltyping_srename) (simp add: inj_on_inv_into)
  then show ?case
    using inj by (simp add: ep_rename_ext srename_inv)
next
  case (Lam x A \<Gamma> M B \<sigma>)
  have "ep_rename ks (\<lblot>x : smono A\<rblot> \<Gamma>) \<turnstile> M : ug (smono B)"
    by (rule Lam.IH) (use Lam.prems Lam.hyps(2) in \<open>auto split: if_splits\<close>)
  then have "\<lblot>x : smono A\<rblot> ep_rename ks \<Gamma> \<turnstile> M : ug (smono B)"
    by (simp add: ep_rename_ext)
  then have "\<lblot>x : srename (ks x) \<sigma>\<rblot> ep_rename ks \<Gamma> \<turnstile> Lam x M : ug (smono (A \<rightarrow> B))"
    using Lam.hyps by (intro mltyping.Lam) simp_all
  then show ?case
    by (simp add: ep_rename_ext)
next
  case (App \<Gamma> M A B N)
  have "ep_rename ks \<Gamma> \<turnstile> M : ug (smono (A \<rightarrow> B))" and "ep_rename ks \<Gamma> \<turnstile> N : ug (smono A)"
    using App.IH App.prems by blast+
  then show ?case by (rule mltyping.App)
next
  case (Id \<Gamma>)
  have "ep_rename ks \<Gamma> \<turnstile> Id : UEnv (ep_rename ks \<Gamma>)"
    using Id.hyps by (intro mltyping.Id) simp
  then have "ep_rename ks \<Gamma> \<turnstile> Id :
      UEnv (ep_rename (\<lambda>x. inv_into (sbnd (the (eplookup \<Gamma> x))) (ks x)) (ep_rename ks \<Gamma>))"
  proof (rule mltyping_ep_rename_ty)
    fix x \<sigma>'
    assume "eplookup (ep_rename ks \<Gamma>) x = Some \<sigma>'"
    then obtain \<sigma> where "eplookup \<Gamma> x = Some \<sigma>" "\<sigma>' = srename (ks x) \<sigma>"
      by (auto simp: eplookup_ep_rename)
    with Id.prems show "inj_on (inv_into (sbnd (the (eplookup \<Gamma> x))) (ks x)) (sbnd \<sigma>')"
      by (simp add: inj_on_inv_into)
  qed
  then show ?case
    using Id.prems by (simp add: ep_rename_inv)
next
  case (Extn \<Gamma> M \<sigma> N x \<tau> \<Gamma>')
  then show ?case by (auto intro: mltyping.Extn)
next
  case (Comp \<Gamma> N \<Gamma>' M \<E>)
  then show ?case by (auto intro: mltyping.Comp)
next
  case (TypeGen \<Gamma> M \<sigma> \<alpha> i)
  then show ?case by (auto intro: mltyping.TypeGen)
next
  case (TypeInst \<Gamma> M \<sigma> A i)
  then show ?case by (auto intro: mltyping.TypeInst)
next
  case (EnvGen \<Gamma> M x \<sigma> \<Gamma>' \<alpha> i)
  then show ?case by (auto intro: mltyping.EnvGen)
next
  case (EnvInst \<Gamma> M x \<sigma> \<Gamma>' A i)
  then show ?case by (auto intro: mltyping.EnvInst)
qed

corollary mltyping_ctx_rename_iff:
  assumes "\<And>x \<sigma>. eplookup \<Gamma> x = Some \<sigma> \<Longrightarrow> inj_on (ks x) (sbnd \<sigma>)"
  shows "ep_rename ks \<Gamma> \<turnstile> M : \<E> \<longleftrightarrow> \<Gamma> \<turnstile> M : \<E>"
proof
  assume "ep_rename ks \<Gamma> \<turnstile> M : \<E>"
  then have "ep_rename (\<lambda>x. inv_into (sbnd (the (eplookup \<Gamma> x))) (ks x)) (ep_rename ks \<Gamma>) \<turnstile> M : \<E>"
  proof (rule mltyping_ctx_rename)
    fix x \<sigma>'
    assume "eplookup (ep_rename ks \<Gamma>) x = Some \<sigma>'"
    then obtain \<sigma> where "eplookup \<Gamma> x = Some \<sigma>" "\<sigma>' = srename (ks x) \<sigma>"
      by (auto simp: eplookup_ep_rename)
    with assms show "inj_on (inv_into (sbnd (the (eplookup \<Gamma> x))) (ks x)) (sbnd \<sigma>')"
      by (simp add: inj_on_inv_into)
  qed
  then show "\<Gamma> \<turnstile> M : \<E>"
    using assms by (simp add: ep_rename_inv)
next
  assume "\<Gamma> \<turnstile> M : \<E>"
  then show "ep_rename ks \<Gamma> \<turnstile> M : \<E>"
    using assms by (rule mltyping_ctx_rename)
qed

end
