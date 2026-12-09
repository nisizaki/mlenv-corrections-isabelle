theory Generic_Instance
  imports ML_Typing
begin

section \<open>Outermost-quantified environment types and the generic instance relation (Section 4.1, part 2)\<close>

text \<open>
  Definitions 17 and 18 and Lemmas 1 and 2 of \<^verbatim>\<open>md/4-1-revised2.md\<close> (notes H7 and H8, and
  note G20 of part 1).

  An outermost-quantified environment type \<open>\<forall>\<nu>\<^sub>1\<dots>\<forall>\<nu>\<^sub>n.E\<close> (Definition 17) is an environment
  scheme \<open>SE m t\<close>: its bound variables of both kinds are quantified at the outside and shared
  by all bindings (in an environment polytype \<open>EP m T\<close> each binding has its own quantifiers).
  Its tail \<open>t\<close> is free (\<open>TFree \<rho>\<close>) or quantified (\<open>TBnd \<rho>\<close>).  If the tail is quantified, it
  does not occur in the types of the bindings (note H7, \<open>tail_only\<close>).  As the validity of the
  contexts (note G22), this condition is stated where it is needed.

  The generic instance relation \<open>\<preceq>\<close> (Definition 18) is defined by the sets of instances, as in
  part 1 (note G20).  Instances are taken by valid instantiations, so a quantified environment
  type variable is instantiated by an environment monotype that respects its prohibited
  variables (note H8).  The instances of an environment polytype with a quantified tail
  \<open>{x\<^sub>1:\<sigma>\<^sub>1}\<cdots>{x\<^sub>n:\<sigma>\<^sub>n}\<forall>\<rho>\<close> are those of \<open>{x\<^sub>1:\<sigma>\<^sub>1}\<cdots>{x\<^sub>n:\<sigma>\<^sub>n}E'\<close> for the environment monotypes \<open>E'\<close>
  such that \<open>[\<rho> := E']\<close> is a type substitution; they may bind more variables.  These are the
  types that rule TailInst gives.
\<close>

subsection \<open>Definition 17: outermost-quantified environment types\<close>

text \<open>\<open>sforall_env \<nu>s E\<close> is \<open>\<forall>\<nu>\<^sub>1\<dots>\<forall>\<nu>\<^sub>n.E\<close> for the list \<open>\<nu>s = [\<nu>\<^sub>1, \<dots>, \<nu>\<^sub>n]\<close> of variables of
  both kinds, as \<open>sforall\<close> for general polytypes.  \<open>tail_only e\<close> is the condition of
  Definition 17 on a quantified tail.\<close>

definition sforall_env :: "(tvar + evar) list \<Rightarrow> envty \<Rightarrow> senv" where
  "sforall_env \<nu>s E = sgen_env (set \<nu>s) (smono_env E)"

lemma sforall_SEnv: "sforall \<nu>s (TEnv E) = SEnv (sforall_env \<nu>s E)"
  by (simp add: sforall_def sforall_env_def)

definition tail_only :: "senv \<Rightarrow> bool" where
  "tail_only e \<longleftrightarrow> (case e of SE m t \<Rightarrow> \<forall>\<rho> s. t = TBnd \<rho> \<longrightarrow> s \<in> fmran' m \<longrightarrow> Inr \<rho> \<notin> Btv s)"

lemma tail_only_TFree [simp]: "tail_only (SE m (TFree \<rho>))"
  by (simp add: tail_only_def)

lemma tail_only_TBnd: "tail_only (SE m (TBnd \<rho>)) \<longleftrightarrow> (\<forall>x s. fmlookup m x = Some s \<longrightarrow> Inr \<rho> \<notin> Btv s)"
  by (auto simp: tail_only_def fmlookup_ran'_iff)

lemma tail_only_smono_env [simp]: "tail_only (smono_env E)"
  by (cases E) simp

lemmas Definition_17 = sforall_env_def tail_only_def

subsection \<open>Definition 18: instances and the generic instance relation\<close>

definition sinsts_env :: "senv \<Rightarrow> envty set" where
  "sinsts_env e = {sinst_env \<phi> e |\<phi>. valid_inst \<phi>}"

text \<open>The instances of an environment polytype with the free tail \<open>\<rho>\<close> are, as in part 1, the
  environment monotypes with the tail \<open>\<rho>\<close>, the same bound variables, and an instance of the
  scheme of each binding.\<close>

definition epinsts_free :: "(var, sty) fmap \<Rightarrow> evar \<Rightarrow> envty set" where
  "epinsts_free m \<rho> = {E. erow E = \<rho> \<and> edom E = fmdom m \<and>
     (\<forall>x \<sigma>. fmlookup m x = Some \<sigma> \<longrightarrow> (\<exists>A. elookup E x = Some A \<and> A \<in> sinsts \<sigma>))}"

text \<open>\<open>tail_inst_ok X E\<close>: \<open>[\<rho> := E]\<close> is a type substitution for \<open>\<rho>\<close> with \<open>PVar(\<rho>) = X\<close> (the
  conditions of rule TailInst).\<close>

definition tail_inst_ok :: "var fset \<Rightarrow> envty \<Rightarrow> bool" where
  "tail_inst_ok X E \<longleftrightarrow> valid_env E \<and> edom E |\<inter>| X = {||} \<and> X |\<subseteq>| pvar (erow E)"

fun epinsts :: "envpoly \<Rightarrow> envty set" where
  "epinsts (EP m (PFree \<rho>)) = epinsts_free m \<rho>"
| "epinsts (EP m (PAll X)) =
     (\<Union>E \<in> {E. tail_inst_ok X E}. epinsts_free (m ++\<^sub>f fmmap smono (ebinds E)) (erow E))"

primrec uinsts :: "upoly \<Rightarrow> ty set" where
  "uinsts (UGen \<sigma>) = sinsts \<sigma>"
| "uinsts (UEnv \<Gamma>) = TEnv ` epinsts \<Gamma>"

definition gen_inst :: "upoly \<Rightarrow> upoly \<Rightarrow> bool"  (infix "\<preceq>" 50) where
  "\<A> \<preceq> \<B> \<longleftrightarrow> uinsts \<B> \<subseteq> uinsts \<A>"

text \<open>For outermost-quantified environment types, which are general polytypes.\<close>

abbreviation gen_inst_env :: "senv \<Rightarrow> senv \<Rightarrow> bool"  (infix "\<preceq>\<^sub>e" 50) where
  "e \<preceq>\<^sub>e e' \<equiv> UGen (SEnv e) \<preceq> UGen (SEnv e')"

lemmas Definition_18 = sinsts_def sinsts_env_def epinsts_free_def tail_inst_ok_def epinsts.simps
  uinsts.simps gen_inst_def

lemma sinsts_SEnv: "sinsts (SEnv e) = TEnv ` sinsts_env e"
  by (auto simp: sinsts_def sinsts_env_def simp del: split_paired_Ex)

lemma gen_inst_env_iff: "e \<preceq>\<^sub>e e' \<longleftrightarrow> sinsts_env e' \<subseteq> sinsts_env e"
  by (auto simp: gen_inst_def sinsts_SEnv)

lemma sinst_env_in_sinsts_env: "valid_inst \<phi> \<Longrightarrow> sinst_env \<phi> e \<in> sinsts_env e"
  unfolding sinsts_env_def by blast

lemma sinst_in_sinsts: "valid_inst \<phi> \<Longrightarrow> sinst \<phi> \<sigma> \<in> sinsts \<sigma>"
  unfolding sinsts_def by blast

lemma sinsts_env_nonempty: "sinsts_env e \<noteq> {}"
  using sinst_env_in_sinsts_env[OF valid_inst_id] by blast

lemma tail_inst_ok_empty: "tail_inst_ok X (Env fmempty (EVar X n))"
  by (simp add: tail_inst_ok_def)

lemma epinsts_free_nonempty: "Env (fmmap (sinst id_subst) m) \<rho> \<in> epinsts_free m \<rho>"
  by (auto simp: epinsts_free_def intro: sinst_in_sinsts)

lemma epinsts_nonempty: "epinsts \<Gamma> \<noteq> {}"
proof (cases \<Gamma>)
  case (EP m T)
  show ?thesis
  proof (cases T)
    case (PFree \<rho>)
    then show ?thesis using EP epinsts_free_nonempty by auto
  next
    case (PAll X)
    have "Env (fmmap (sinst id_subst) m) (EVar X 0) \<in> epinsts (EP m (PAll X))"
      unfolding epinsts.simps
    proof (rule UN_I)
      show "Env fmempty (EVar X 0) \<in> {E. tail_inst_ok X E}" by (simp add: tail_inst_ok_empty)
      show "Env (fmmap (sinst id_subst) m) (EVar X 0) \<in>
          epinsts_free (m ++\<^sub>f fmmap smono (ebinds (Env fmempty (EVar X 0)))) (erow (Env fmempty (EVar X 0)))"
        using epinsts_free_nonempty[of m "EVar X 0"] by simp
    qed
    then show ?thesis using EP PAll by blast
  qed
qed

lemma uinsts_nonempty: "uinsts \<A> \<noteq> {}"
  by (cases \<A>) (auto simp: sinsts_nonempty epinsts_nonempty)

text \<open>An environment monotype has the instances \<open>{E}\<close> as a general polytype and as an
  environment polytype, so the identification of note G11 respects instances.\<close>

lemma epinsts_ep_mono [simp]: "epinsts (ep_mono E) = {E}"
proof -
  have "E' \<in> epinsts_free (fmmap smono (ebinds E)) (erow E) \<longleftrightarrow> E' = E" for E'
  proof
    assume E': "E' \<in> epinsts_free (fmmap smono (ebinds E)) (erow E)"
    show "E' = E"
    proof (rule env_eqI)
      show "erow E' = erow E" using E' by (simp add: epinsts_free_def)
      fix x
      show "elookup E' x = elookup E x"
      proof (cases "elookup E x")
        case None
        then have "x |\<notin>| edom E" by (simp add: elookup_None_iff)
        with E' have "x |\<notin>| edom E'" by (simp add: epinsts_free_def)
        then have "elookup E' x = None" by (simp add: elookup_None_iff)
        with None show ?thesis by simp
      next
        case (Some A)
        then have "fmlookup (fmmap smono (ebinds E)) x = Some (smono A)"
          by simp
        with E' obtain A' where "elookup E' x = Some A'" "A' \<in> sinsts (smono A)"
          unfolding epinsts_free_def by blast
        with Some show ?thesis by simp
      qed
    qed
  next
    assume "E' = E"
    then show "E' \<in> epinsts_free (fmmap smono (ebinds E)) (erow E)"
      by (auto simp: epinsts_free_def)
  qed
  then show ?thesis by (auto simp: ep_mono_def)
qed

lemma uinsts_ucanon [simp]: "uinsts (ucanon \<A>) = uinsts \<A>"
proof (induction \<A> rule: ucanon.induct)
  case (1 m t)
  show ?case
  proof (cases "Btv_env (SE m t) = {}")
    case True
    then obtain E where E: "SE m t = smono_env E"
      using Btv_env_empty_iff by blast
    then have "ucanon (UGen (SEnv (SE m t))) = UEnv (ep_mono E)"
      by simp
    moreover have "uinsts (UGen (SEnv (SE m t))) = {TEnv E}"
      using E by (metis sinsts_smono smono.simps(2) uinsts.simps(1))
    ultimately show ?thesis by simp
  next
    case False
    then show ?thesis by (simp only: ucanon.simps if_False)
  qed
qed simp_all

lemma uinsts_ug [simp]: "uinsts (ug \<sigma>) = sinsts \<sigma>"
  by (simp add: ug_def)

subsubsection \<open>Instances of environment polytypes with a quantified tail\<close>

text \<open>Formalization only: the restriction of an environment monotype to a set of variables,
  and the instances of \<open>{x\<^sub>1:\<sigma>\<^sub>1}\<cdots>{x\<^sub>n:\<sigma>\<^sub>n}\<forall>\<rho>\<close> described by the bindings of \<open>x\<^sub>1, \<dots>, x\<^sub>n\<close> and the
  rest (the instance \<open>E'\<close> of the tail).\<close>

lemma valid_env_iff_lookup:
  "valid_env E \<longleftrightarrow> edom E |\<subseteq>| pvar (erow E) \<and> (\<forall>x A. elookup E x = Some A \<longrightarrow> valid_ty A)"
  by (cases E) simp

definition env_restrict :: "var fset \<Rightarrow> envty \<Rightarrow> envty" where
  "env_restrict D E = Env (fmrestrict_fset D (ebinds E)) (erow E)"

lemma erow_env_restrict [simp]: "erow (env_restrict D E) = erow E"
  and elookup_env_restrict [simp]: "elookup (env_restrict D E) x = (if x |\<in>| D then elookup E x else None)"
  and edom_env_restrict [simp]: "edom (env_restrict D E) = edom E |\<inter>| D"
  by (simp_all add: env_restrict_def fmdom'_restrict_fset_precise)

lemma fmlookup_add_ebinds_smono:
  "fmlookup (m ++\<^sub>f fmmap smono (ebinds E)) x =
    (if x |\<in>| edom E then map_option smono (elookup E x) else fmlookup m x)"
  by simp

lemma epinsts_PAll_iff:
  assumes dX: "fmdom m |\<subseteq>| X"
  shows "E \<in> epinsts (EP m (PAll X)) \<longleftrightarrow>
    fmdom m |\<subseteq>| edom E \<and> (\<forall>x \<sigma>. fmlookup m x = Some \<sigma> \<longrightarrow> (\<exists>A. elookup E x = Some A \<and> A \<in> sinsts \<sigma>)) \<and>
    tail_inst_ok X (env_restrict (edom E |-| fmdom m) E)"
proof
  assume "E \<in> epinsts (EP m (PAll X))"
  then obtain E' where t: "tail_inst_ok X E'"
    and E: "E \<in> epinsts_free (m ++\<^sub>f fmmap smono (ebinds E')) (erow E')"
    by auto
  have disj: "edom E' |\<inter>| X = {||}" using t by (simp add: tail_inst_ok_def)
  have row: "erow E = erow E'" and dom: "edom E = fmdom m |\<union>| edom E'"
    and bs: "\<And>x \<sigma>. fmlookup (m ++\<^sub>f fmmap smono (ebinds E')) x = Some \<sigma> \<Longrightarrow>
      \<exists>A. elookup E x = Some A \<and> A \<in> sinsts \<sigma>"
    using E by (auto simp: epinsts_free_def)
  have notE': "x |\<notin>| edom E'" if "x |\<in>| fmdom m" for x
    using that dX disj by blast
  have "fmdom m |\<subseteq>| edom E" using dom by auto
  moreover have "\<exists>A. elookup E x = Some A \<and> A \<in> sinsts \<sigma>" if "fmlookup m x = Some \<sigma>" for x \<sigma>
  proof -
    have "x |\<notin>| edom E'" using notE' that by (auto intro: fmdomI)
    with that have "fmlookup (m ++\<^sub>f fmmap smono (ebinds E')) x = Some \<sigma>" by simp
    then show ?thesis by (rule bs)
  qed
  moreover have "env_restrict (edom E |-| fmdom m) E = E'"
  proof (rule env_eqI)
    show "erow (env_restrict (edom E |-| fmdom m) E) = erow E'" using row by simp
    fix x
    show "elookup (env_restrict (edom E |-| fmdom m) E) x = elookup E' x"
    proof (cases "x |\<in>| edom E'")
      case True
      then obtain C where C: "elookup E' x = Some C"
        by (cases "elookup E' x") (auto simp: elookup_None_iff)
      have "x |\<notin>| fmdom m" using True notE' by blast
      moreover have "fmlookup (m ++\<^sub>f fmmap smono (ebinds E')) x = Some (smono C)"
        using True C by simp
      then have "elookup E x = Some C" using bs by fastforce
      ultimately show ?thesis using True C dom by simp
    next
      case False
      then have "elookup E' x = None" by (simp add: elookup_None_iff)
      moreover have "x |\<notin>| edom E |-| fmdom m" using False dom by auto
      ultimately show ?thesis by auto
    qed
  qed
  ultimately show "fmdom m |\<subseteq>| edom E \<and>
      (\<forall>x \<sigma>. fmlookup m x = Some \<sigma> \<longrightarrow> (\<exists>A. elookup E x = Some A \<and> A \<in> sinsts \<sigma>)) \<and>
      tail_inst_ok X (env_restrict (edom E |-| fmdom m) E)"
    using t by simp
next
  assume "fmdom m |\<subseteq>| edom E \<and>
      (\<forall>x \<sigma>. fmlookup m x = Some \<sigma> \<longrightarrow> (\<exists>A. elookup E x = Some A \<and> A \<in> sinsts \<sigma>)) \<and>
      tail_inst_ok X (env_restrict (edom E |-| fmdom m) E)"
  then have dm: "fmdom m |\<subseteq>| edom E"
    and bm: "\<And>x \<sigma>. fmlookup m x = Some \<sigma> \<Longrightarrow> \<exists>A. elookup E x = Some A \<and> A \<in> sinsts \<sigma>"
    and t: "tail_inst_ok X (env_restrict (edom E |-| fmdom m) E)"
    by blast+
  let ?E' = "env_restrict (edom E |-| fmdom m) E"
  have "E \<in> epinsts_free (m ++\<^sub>f fmmap smono (ebinds ?E')) (erow ?E')"
    unfolding epinsts_free_def
  proof (intro CollectI conjI allI impI)
    show "erow E = erow ?E'" by simp
    show "edom E = fmdom (m ++\<^sub>f fmmap smono (ebinds ?E'))"
      using dm by auto
    fix x \<sigma>
    assume x: "fmlookup (m ++\<^sub>f fmmap smono (ebinds ?E')) x = Some \<sigma>"
    show "\<exists>A. elookup E x = Some A \<and> A \<in> sinsts \<sigma>"
    proof (cases "x |\<in>| edom ?E'")
      case True
      with x obtain C where "elookup ?E' x = Some C" "\<sigma> = smono C"
        by (auto simp del: elookup_env_restrict edom_env_restrict)
      then show ?thesis using True by (auto split: if_splits)
    next
      case False
      with x have "fmlookup m x = Some \<sigma>" by (auto split: if_splits)
      then show ?thesis by (rule bm)
    qed
  qed
  with t show "E \<in> epinsts (EP m (PAll X))" by auto
qed

lemma epinsts_PAll_I:
  "tail_inst_ok X E' \<Longrightarrow> E \<in> epinsts_free (m ++\<^sub>f fmmap smono (ebinds E')) (erow E') \<Longrightarrow>
    E \<in> epinsts (EP m (PAll X))"
  unfolding epinsts.simps by blast

lemma epinsts_PAll_E:
  assumes "E \<in> epinsts (EP m (PAll X))"
  obtains E' where "tail_inst_ok X E'" and "E \<in> epinsts_free (m ++\<^sub>f fmmap smono (ebinds E')) (erow E')"
  using assms unfolding epinsts.simps by blast

lemma epinsts_PAll_empty:
  "Env (fmmap (sinst id_subst) m) (EVar X n) \<in> epinsts (EP m (PAll X))"
proof (rule epinsts_PAll_I)
  show "tail_inst_ok X (Env fmempty (EVar X n))" by (rule tail_inst_ok_empty)
  show "Env (fmmap (sinst id_subst) m) (EVar X n) \<in>
      epinsts_free (m ++\<^sub>f fmmap smono (ebinds (Env fmempty (EVar X n)))) (erow (Env fmempty (EVar X n)))"
    using epinsts_free_nonempty[of m "EVar X n"] by simp
qed

text \<open>An instance with the instance \<open>A\<close> of the binding of \<open>x\<close>.\<close>

lemma epinsts_free_upd:
  assumes E: "E \<in> epinsts_free m' \<rho>" and \<tau>: "fmlookup m' x = Some \<tau>" and A: "A \<in> sinsts \<tau>"
  shows "\<lbrace>x : A\<rbrace> env_drop x E \<in> epinsts_free m' \<rho>"
  unfolding epinsts_free_def
proof (intro CollectI conjI allI impI)
  show "erow (\<lbrace>x : A\<rbrace> env_drop x E) = \<rho>" using E by (simp add: epinsts_free_def)
  have "x |\<in>| fmdom m'" using \<tau> by (rule fmdomI)
  then show "edom (\<lbrace>x : A\<rbrace> env_drop x E) = fmdom m'" using E by (auto simp: epinsts_free_def)
  fix y \<sigma>'
  assume y: "fmlookup m' y = Some \<sigma>'"
  show "\<exists>A'. elookup (\<lbrace>x : A\<rbrace> env_drop x E) y = Some A' \<and> A' \<in> sinsts \<sigma>'"
  proof (cases "y = x")
    case True
    with y \<tau> A show ?thesis by simp
  next
    case False
    with y E show ?thesis by (auto simp: epinsts_free_def)
  qed
qed

text \<open>The three conditions of Definition 18.\<close>

lemma Definition_18_cond1:
  assumes "valid_inst \<phi>"
  shows "UGen \<sigma> \<preceq> UGen (smono (sinst \<phi> \<sigma>))"
  using assms by (auto simp: gen_inst_def sinsts_def simp del: split_paired_Ex)

lemma Definition_18_cond2:
  "UGen \<sigma> \<preceq> UGen \<tau> \<longleftrightarrow> (\<forall>A. UGen \<tau> \<preceq> UGen (smono A) \<longrightarrow> UGen \<sigma> \<preceq> UGen (smono A))"
  by (auto simp: gen_inst_def)

text \<open>Condition 3 for environment polytypes with the same free tail and the same bound
  variables, as in part 1.\<close>

lemma Definition_18_cond3:
  assumes "fmdom m = fmdom m'"
  shows "UEnv (EP m (PFree \<rho>)) \<preceq> UEnv (EP m' (PFree \<rho>)) \<longleftrightarrow>
    (\<forall>x \<sigma> \<tau>. fmlookup m x = Some \<sigma> \<longrightarrow> fmlookup m' x = Some \<tau> \<longrightarrow> UGen \<sigma> \<preceq> UGen \<tau>)"
proof
  assume le: "UEnv (EP m (PFree \<rho>)) \<preceq> UEnv (EP m' (PFree \<rho>))"
  show "\<forall>x \<sigma> \<tau>. fmlookup m x = Some \<sigma> \<longrightarrow> fmlookup m' x = Some \<tau> \<longrightarrow> UGen \<sigma> \<preceq> UGen \<tau>"
  proof (intro allI impI)
    fix x \<sigma> \<tau>
    assume \<sigma>: "fmlookup m x = Some \<sigma>" and \<tau>: "fmlookup m' x = Some \<tau>"
    show "UGen \<sigma> \<preceq> UGen \<tau>"
      unfolding gen_inst_def uinsts.simps
    proof
      fix A
      assume A: "A \<in> sinsts \<tau>"
      let ?Ez = "Env (fmmap (sinst id_subst) m') \<rho>"
      let ?E = "\<lbrace>x : A\<rbrace> env_drop x ?Ez"
      have E0: "?Ez \<in> epinsts_free m' \<rho>" by (rule epinsts_free_nonempty)
      have "?E \<in> epinsts_free m' \<rho>"
        using E0 \<tau> A by (rule epinsts_free_upd)
      then have "TEnv ?E \<in> TEnv ` epinsts_free m \<rho>"
        using le by (auto simp: gen_inst_def)
      then have "?E \<in> epinsts_free m \<rho>" by auto
      then have "\<forall>y \<sigma>'. fmlookup m y = Some \<sigma>' \<longrightarrow> (\<exists>A'. elookup ?E y = Some A' \<and> A' \<in> sinsts \<sigma>')"
        by (simp add: epinsts_free_def)
      then have "\<exists>A'. elookup ?E x = Some A' \<and> A' \<in> sinsts \<sigma>"
        using \<sigma> by blast
      then show "A \<in> sinsts \<sigma>" by simp
    qed
  qed
next
  assume H: "\<forall>x \<sigma> \<tau>. fmlookup m x = Some \<sigma> \<longrightarrow> fmlookup m' x = Some \<tau> \<longrightarrow> UGen \<sigma> \<preceq> UGen \<tau>"
  show "UEnv (EP m (PFree \<rho>)) \<preceq> UEnv (EP m' (PFree \<rho>))"
    unfolding gen_inst_def uinsts.simps
  proof
    fix T
    assume "T \<in> TEnv ` epinsts (EP m' (PFree \<rho>))"
    then obtain E where T: "T = TEnv E" and E: "E \<in> epinsts_free m' \<rho>" by auto
    have "E \<in> epinsts_free m \<rho>"
      unfolding epinsts_free_def
    proof (intro CollectI conjI allI impI)
      show "erow E = \<rho>" and "edom E = fmdom m"
        using E assms by (simp_all add: epinsts_free_def)
      fix x \<sigma>
      assume \<sigma>: "fmlookup m x = Some \<sigma>"
      then have "x |\<in>| fmdom m'"
        using assms by (auto intro: fmdomI)
      then obtain \<tau> where \<tau>: "fmlookup m' x = Some \<tau>"
        by (auto simp: fmlookup_dom_iff)
      with E obtain A where "elookup E x = Some A" "A \<in> sinsts \<tau>"
        by (auto simp: epinsts_free_def)
      moreover have "sinsts \<tau> \<subseteq> sinsts \<sigma>"
        using H \<sigma> \<tau> by (auto simp: gen_inst_def)
      ultimately show "\<exists>A. elookup E x = Some A \<and> A \<in> sinsts \<sigma>" by blast
    qed
    with T show "T \<in> TEnv ` epinsts (EP m (PFree \<rho>))" by simp
  qed
qed

text \<open>Condition 3 for an environment polytype with a quantified tail \<open>{x\<^sub>1:\<sigma>\<^sub>1}\<cdots>{x\<^sub>n:\<sigma>\<^sub>n}\<forall>\<rho>\<close>
  (note H8): it is more general than \<open>{x\<^sub>1:\<tau>\<^sub>1}\<cdots>{x\<^sub>n:\<tau>\<^sub>n}{z\<^sub>1:\<tau>'\<^sub>1}\<cdots>{z\<^sub>m:\<tau>'\<^sub>m}\<pi>'\<close> iff
  \<open>\<sigma>\<^sub>i \<preceq> \<tau>\<^sub>i\<close>, no \<open>z\<^sub>j\<close> is in \<open>PVar(\<rho>)\<close>, and \<open>PVar(\<rho>) \<subseteq> PVar(\<rho>'')\<close> for the environment type
  variable \<open>\<rho>''\<close> of the tail \<open>\<pi>'\<close> (free or quantified).  Both environment polytypes are well
  formed.\<close>

lemma epinsts_upd:
  assumes E: "E \<in> epinsts (EP m' T')" and \<tau>: "fmlookup m' x = Some \<tau>" and A: "A \<in> sinsts \<tau>"
    and d: "fmdom m' |\<subseteq>| eptpvar T'"
  shows "\<lbrace>x : A\<rbrace> env_drop x E \<in> epinsts (EP m' T')"
proof (cases T')
  case (PFree \<rho>)
  then show ?thesis using E \<tau> A epinsts_free_upd by simp
next
  case (PAll Y)
  obtain E'' where t: "tail_inst_ok Y E''"
    and E'': "E \<in> epinsts_free (m' ++\<^sub>f fmmap smono (ebinds E'')) (erow E'')"
    using E PAll by (auto elim: epinsts_PAll_E)
  have "x |\<in>| Y" using d \<tau> PAll by (auto intro: fmdomI)
  then have "x |\<notin>| edom E''" using t by (auto simp: tail_inst_ok_def)
  then have \<tau>': "fmlookup (m' ++\<^sub>f fmmap smono (ebinds E'')) x = Some \<tau>" using \<tau> by simp
  have "\<lbrace>x : A\<rbrace> env_drop x E \<in> epinsts_free (m' ++\<^sub>f fmmap smono (ebinds E'')) (erow E'')"
    using E'' \<tau>' A by (rule epinsts_free_upd)
  then show ?thesis unfolding PAll by (rule epinsts_PAll_I[OF t])
qed

lemma epinsts_min:
  obtains E where "E \<in> epinsts (EP m' T')" and "edom E = fmdom m'" and "pvar (erow E) = eptpvar T'"
proof (cases T')
  case (PFree \<rho>)
  then show ?thesis using that[of "Env (fmmap (sinst id_subst) m') \<rho>"] epinsts_free_nonempty
    by (simp add: epinsts_free_def)
next
  case (PAll Y)
  let ?E = "Env (fmmap (sinst id_subst) m') (EVar Y 0)"
  have "?E \<in> epinsts (EP m' (PAll Y))" by (rule epinsts_PAll_empty)
  moreover have "edom ?E = fmdom m'" by simp
  moreover have "pvar (erow ?E) = eptpvar T'" using PAll by simp
  ultimately show ?thesis using that PAll by blast
qed

lemma Definition_18_cond3_PAll:
  assumes v: "valid_ep (EP m (PAll X))" and v': "valid_ep (EP m' T')"
  shows "UEnv (EP m (PAll X)) \<preceq> UEnv (EP m' T') \<longleftrightarrow>
    fmdom m |\<subseteq>| fmdom m' \<and> (fmdom m' |-| fmdom m) |\<inter>| X = {||} \<and> X |\<subseteq>| eptpvar T' \<and>
    (\<forall>x \<sigma> \<tau>. fmlookup m x = Some \<sigma> \<longrightarrow> fmlookup m' x = Some \<tau> \<longrightarrow> UGen \<sigma> \<preceq> UGen \<tau>)"
proof
  have dX: "fmdom m |\<subseteq>| X" using v by simp
  have d': "fmdom m' |\<subseteq>| eptpvar T'" using v' by simp
  assume le: "UEnv (EP m (PAll X)) \<preceq> UEnv (EP m' T')"
  have inst: "E \<in> epinsts (EP m (PAll X))" if "E \<in> epinsts (EP m' T')" for E
    using le that by (auto simp: gen_inst_def)
  obtain E where E: "E \<in> epinsts (EP m' T')" and Edom: "edom E = fmdom m'"
    and Erow: "pvar (erow E) = eptpvar T'"
    by (rule epinsts_min)
  have E1: "fmdom m |\<subseteq>| edom E" and
    E3: "tail_inst_ok X (env_restrict (edom E |-| fmdom m) E)"
    using inst[OF E] epinsts_PAll_iff[OF dX] by blast+
  have "fmdom m |\<subseteq>| fmdom m'" using E1 Edom by simp
  moreover have "(fmdom m' |-| fmdom m) |\<inter>| X = {||}"
    using E3 Edom by (auto simp: tail_inst_ok_def)
  moreover have "X |\<subseteq>| eptpvar T'"
    using E3 Erow by (simp add: tail_inst_ok_def)
  moreover have "UGen \<sigma> \<preceq> UGen \<tau>" if \<sigma>: "fmlookup m x = Some \<sigma>" and \<tau>: "fmlookup m' x = Some \<tau>" for x \<sigma> \<tau>
    unfolding gen_inst_def uinsts.simps
  proof
    fix A
    assume A: "A \<in> sinsts \<tau>"
    have "\<lbrace>x : A\<rbrace> env_drop x E \<in> epinsts (EP m' T')"
      using E \<tau> A d' by (rule epinsts_upd)
    then have "\<lbrace>x : A\<rbrace> env_drop x E \<in> epinsts (EP m (PAll X))" by (rule inst)
    then have "\<exists>A'. elookup (\<lbrace>x : A\<rbrace> env_drop x E) x = Some A' \<and> A' \<in> sinsts \<sigma>"
      using epinsts_PAll_iff[OF dX] \<sigma> by blast
    then show "A \<in> sinsts \<sigma>" by simp
  qed
  ultimately show "fmdom m |\<subseteq>| fmdom m' \<and> (fmdom m' |-| fmdom m) |\<inter>| X = {||} \<and> X |\<subseteq>| eptpvar T' \<and>
      (\<forall>x \<sigma> \<tau>. fmlookup m x = Some \<sigma> \<longrightarrow> fmlookup m' x = Some \<tau> \<longrightarrow> UGen \<sigma> \<preceq> UGen \<tau>)"
    by blast
next
  have dX: "fmdom m |\<subseteq>| X" using v by simp
  have d': "fmdom m' |\<subseteq>| eptpvar T'" and vb': "\<And>x s. fmlookup m' x = Some s \<Longrightarrow> valid_sty s"
    using v' by auto
  assume "fmdom m |\<subseteq>| fmdom m' \<and> (fmdom m' |-| fmdom m) |\<inter>| X = {||} \<and> X |\<subseteq>| eptpvar T' \<and>
      (\<forall>x \<sigma> \<tau>. fmlookup m x = Some \<sigma> \<longrightarrow> fmlookup m' x = Some \<tau> \<longrightarrow> UGen \<sigma> \<preceq> UGen \<tau>)"
  then have dm: "fmdom m |\<subseteq>| fmdom m'" and dz: "(fmdom m' |-| fmdom m) |\<inter>| X = {||}"
    and XT: "X |\<subseteq>| eptpvar T'"
    and bind: "\<And>x \<sigma> \<tau>. fmlookup m x = Some \<sigma> \<Longrightarrow> fmlookup m' x = Some \<tau> \<Longrightarrow> UGen \<sigma> \<preceq> UGen \<tau>"
    by blast+
  show "UEnv (EP m (PAll X)) \<preceq> UEnv (EP m' T')"
    unfolding gen_inst_def uinsts.simps
  proof
    fix T
    assume "T \<in> TEnv ` epinsts (EP m' T')"
    then obtain E where T: "T = TEnv E" and E: "E \<in> epinsts (EP m' T')" by blast
    text \<open>The instance \<open>E\<close> consists of instances of the bindings of \<open>m'\<close> and an instance \<open>E''\<close>
      of the tail \<open>T'\<close> (no bindings for a free tail).\<close>
    obtain E'' where E'': "tail_inst_ok (eptpvar T') E''"
      and inE: "E \<in> epinsts_free (m' ++\<^sub>f fmmap smono (ebinds E'')) (erow E'')"
    proof (cases T')
      case (PFree \<rho>)
      have "tail_inst_ok (eptpvar T') (Env fmempty \<rho>)"
        using PFree by (simp add: tail_inst_ok_def)
      moreover have "E \<in> epinsts_free (m' ++\<^sub>f fmmap smono (ebinds (Env fmempty \<rho>))) (erow (Env fmempty \<rho>))"
        using E PFree by simp
      ultimately show ?thesis by (rule that)
    next
      case (PAll Y)
      from E PAll obtain E1 where "tail_inst_ok Y E1"
        and "E \<in> epinsts_free (m' ++\<^sub>f fmmap smono (ebinds E1)) (erow E1)"
        by (auto elim: epinsts_PAll_E)
      then show ?thesis using PAll by (intro that) simp_all
    qed
    have t'': "valid_env E''" "edom E'' |\<inter>| eptpvar T' = {||}" "eptpvar T' |\<subseteq>| pvar (erow E'')"
      using E'' by (simp_all add: tail_inst_ok_def)
    have row: "erow E = erow E''" and dom: "edom E = fmdom m' |\<union>| edom E''"
      and bs: "\<And>x \<sigma>. fmlookup (m' ++\<^sub>f fmmap smono (ebinds E'')) x = Some \<sigma> \<Longrightarrow>
        \<exists>A. elookup E x = Some A \<and> A \<in> sinsts \<sigma>"
      using inE by (auto simp: epinsts_free_def)
    have notE'': "x |\<notin>| edom E''" if "x |\<in>| fmdom m'" for x
      using that d' t''(2) by blast
    have lk_m': "\<exists>A. elookup E x = Some A \<and> A \<in> sinsts \<tau>" if "fmlookup m' x = Some \<tau>" for x \<tau>
    proof -
      have "x |\<notin>| edom E''" using notE'' that by (auto intro: fmdomI)
      with that have "fmlookup (m' ++\<^sub>f fmmap smono (ebinds E'')) x = Some \<tau>" by simp
      then show ?thesis by (rule bs)
    qed
    have lk_E'': "elookup E x = elookup E'' x" if xE: "x |\<in>| edom E''" for x
    proof -
      obtain C where C: "elookup E'' x = Some C"
        using xE by (cases "elookup E'' x") (auto simp: elookup_None_iff)
      have "fmlookup (m' ++\<^sub>f fmmap smono (ebinds E'')) x = Some (smono C)" using xE C by simp
      then have "elookup E x = Some C" using bs by fastforce
      with C show ?thesis by simp
    qed
    let ?R = "env_restrict (edom E |-| fmdom m) E"
    have "tail_inst_ok X ?R"
      unfolding tail_inst_ok_def
    proof (intro conjI)
      have "edom ?R |\<subseteq>| pvar (erow E'')"
      proof
        fix z
        assume "z |\<in>| edom ?R"
        then have z: "z |\<in>| edom E" "z |\<notin>| fmdom m" by auto
        show "z |\<in>| pvar (erow E'')"
        proof (cases "z |\<in>| fmdom m'")
          case True
          then show ?thesis using d' t''(3) by blast
        next
          case False
          then have "z |\<in>| edom E''" using z dom by auto
          then show ?thesis using valid_env_edom_pvar[OF t''(1)] by blast
        qed
      qed
      moreover have "valid_ty C" if "elookup ?R z = Some C" for z C
      proof -
        from that have zE: "z |\<in>| edom E |-| fmdom m" and C: "elookup E z = Some C"
          by (auto split: if_splits)
        show ?thesis
        proof (cases "z |\<in>| fmdom m'")
          case True
          then obtain \<tau> where \<tau>: "fmlookup m' z = Some \<tau>" by (auto simp: fmlookup_dom_iff)
          from lk_m'[OF \<tau>] C have "C \<in> sinsts \<tau>" by auto
          then show ?thesis using vb'[OF \<tau>] by (rule valid_sinsts[rotated])
        next
          case False
          then have "z |\<in>| edom E''" using zE dom by auto
          then have "elookup E'' z = Some C" using lk_E'' C by simp
          then show ?thesis by (rule valid_ty_elookup[OF t''(1)])
        qed
      qed
      ultimately show "valid_env ?R"
        using row by (simp add: valid_env_iff_lookup)
      show "edom ?R |\<inter>| X = {||}"
      proof -
        have "edom ?R |\<subseteq>| (fmdom m' |-| fmdom m) |\<union>| edom E''" using dom by auto
        moreover have "edom E'' |\<inter>| X = {||}" using t''(2) XT by blast
        ultimately show ?thesis using dz by blast
      qed
      show "X |\<subseteq>| pvar (erow ?R)" using XT t''(3) row by auto
    qed
    moreover have "fmdom m |\<subseteq>| edom E" using dm dom by auto
    moreover have "\<exists>A. elookup E x = Some A \<and> A \<in> sinsts \<sigma>" if \<sigma>: "fmlookup m x = Some \<sigma>" for x \<sigma>
    proof -
      have "x |\<in>| fmdom m'" using dm \<sigma> by (auto intro: fmdomI)
      then obtain \<tau> where \<tau>: "fmlookup m' x = Some \<tau>" by (auto simp: fmlookup_dom_iff)
      then obtain A where A: "elookup E x = Some A" "A \<in> sinsts \<tau>" using lk_m' by blast
      moreover have "sinsts \<tau> \<subseteq> sinsts \<sigma>" using bind[OF \<sigma> \<tau>] by (simp add: gen_inst_def)
      ultimately show ?thesis by blast
    qed
    ultimately have "E \<in> epinsts (EP m (PAll X))"
      using epinsts_PAll_iff[OF dX] by blast
    with T show "T \<in> TEnv ` epinsts (EP m (PAll X))" by blast
  qed
qed

text \<open>An environment polytype with a free tail is never more general than one with a quantified
  tail, whose instances have arbitrary tails.\<close>

lemma not_gen_inst_PFree_PAll: "\<not> UEnv (EP m (PFree \<rho>)) \<preceq> UEnv (EP m' (PAll Y))"
proof
  assume le: "UEnv (EP m (PFree \<rho>)) \<preceq> UEnv (EP m' (PAll Y))"
  have "Env (fmmap (sinst id_subst) m') (EVar Y n) \<in> epinsts_free m \<rho>" for n
  proof -
    have "TEnv (Env (fmmap (sinst id_subst) m') (EVar Y n)) \<in> uinsts (UEnv (EP m' (PAll Y)))"
      using epinsts_PAll_empty[of m' Y n] by simp
    then have "TEnv (Env (fmmap (sinst id_subst) m') (EVar Y n)) \<in> uinsts (UEnv (EP m (PFree \<rho>)))"
      using le by (auto simp: gen_inst_def)
    then show ?thesis by auto
  qed
  then have "EVar Y n = \<rho>" for n by (simp add: epinsts_free_def)
  then have "EVar Y 0 = \<rho>" and "EVar Y 1 = \<rho>" by blast+
  then have "EVar Y 0 = EVar Y 1" by (simp only:)
  then show False by simp
qed

text \<open>The examples after Definition 18, as in part 1: \<open>\<forall>\<alpha>.\<alpha> \<rightarrow> \<alpha> \<le> \<forall>\<alpha>.(\<alpha> \<rightarrow> \<alpha>) \<rightarrow> (\<alpha> \<rightarrow> \<alpha>)\<close>, and
  \<open>\<forall>\<alpha>.({x : \<alpha> \<rightarrow> \<alpha>}\<rho>)\<close> and \<open>{x : \<forall>\<alpha>.\<alpha> \<rightarrow> \<alpha>}\<rho>\<close> are generic instances of each other, although
  they are different united polytypes (\<open>\<preceq>\<close> is not anti-symmetric).\<close>

lemma example_4_1_gen_inst:
  "UGen (SFun (SBnd 0) (SBnd 0)) \<preceq> UGen (SFun (SFun (SBnd 0) (SBnd 0)) (SFun (SBnd 0) (SBnd 0)))"
  unfolding gen_inst_def uinsts.simps
proof
  fix A
  assume "A \<in> sinsts (SFun (SFun (SBnd 0) (SBnd 0)) (SFun (SBnd 0) (SBnd 0)))"
  then obtain \<phi> where \<phi>: "valid_inst \<phi>" and A: "A = sinst \<phi> (SFun (SFun (SBnd 0) (SBnd 0)) (SFun (SBnd 0) (SBnd 0)))"
    by (auto simp: sinsts_def simp del: split_paired_Ex)
  let ?\<psi> = "tsingle 0 (fst \<phi> 0 \<rightarrow> fst \<phi> 0)"
  have v: "valid_inst ?\<psi>" using \<phi> by (intro valid_inst_tsingle) (simp add: valid_instD)
  have A': "A = sinst ?\<psi> (SFun (SBnd 0) (SBnd 0))" using A by (simp add: tsingle_def)
  show "A \<in> sinsts (SFun (SBnd 0) (SBnd 0))" unfolding A' using v by (rule sinst_in_sinsts)
qed

lemma example_4_1_not_antisym:
  fixes x :: var and \<rho> :: evar
  defines "\<A> \<equiv> UGen (SEnv (SE (fmupd x (SFun (SBnd 0) (SBnd 0)) fmempty) (TFree \<rho>)))"
    and "\<B> \<equiv> UEnv (EP (fmupd x (SFun (SBnd 0) (SBnd 0)) fmempty) (PFree \<rho>))"
  shows "\<A> \<preceq> \<B>" and "\<B> \<preceq> \<A>" and "\<A> \<noteq> \<B>"
proof -
  have inst_e: "sinst_env \<phi> (SE (fmupd x (SFun (SBnd 0) (SBnd 0)) fmempty) (TFree \<rho>)) =
      Env (fmupd x (fst \<phi> 0 \<rightarrow> fst \<phi> 0) fmempty) \<rho>" for \<phi>
    by (simp add: fmmap_fmupd)
  have "uinsts \<A> = {TEnv (Env (fmupd x (B \<rightarrow> B) fmempty) \<rho>) |B. valid_ty B}"
  proof
    show "uinsts \<A> \<subseteq> {TEnv (Env (fmupd x (B \<rightarrow> B) fmempty) \<rho>) |B. valid_ty B}"
    proof
      fix T
      assume "T \<in> uinsts \<A>"
      then obtain \<phi> where \<phi>: "valid_inst \<phi>"
        and T: "T = TEnv (sinst_env \<phi> (SE (fmupd x (SFun (SBnd 0) (SBnd 0)) fmempty) (TFree \<rho>)))"
        unfolding \<A>_def by (auto simp: sinsts_SEnv sinsts_env_def)
      have "valid_ty (fst \<phi> 0)" using \<phi> by (rule valid_instD)
      then show "T \<in> {TEnv (Env (fmupd x (B \<rightarrow> B) fmempty) \<rho>) |B. valid_ty B}"
        using T inst_e by blast
    qed
    show "{TEnv (Env (fmupd x (B \<rightarrow> B) fmempty) \<rho>) |B. valid_ty B} \<subseteq> uinsts \<A>"
    proof
      fix T
      assume "T \<in> {TEnv (Env (fmupd x (B \<rightarrow> B) fmempty) \<rho>) |B. valid_ty B}"
      then obtain B where B: "valid_ty B" and T: "T = TEnv (Env (fmupd x (B \<rightarrow> B) fmempty) \<rho>)"
        by blast
      have T': "T = TEnv (sinst_env (tsingle 0 B) (SE (fmupd x (SFun (SBnd 0) (SBnd 0)) fmempty) (TFree \<rho>)))"
        using T inst_e by (simp add: tsingle_def)
      have "valid_inst (tsingle 0 B)" using B by (rule valid_inst_tsingle)
      then have "sinst_env (tsingle 0 B) (SE (fmupd x (SFun (SBnd 0) (SBnd 0)) fmempty) (TFree \<rho>)) \<in>
          sinsts_env (SE (fmupd x (SFun (SBnd 0) (SBnd 0)) fmempty) (TFree \<rho>))"
        by (rule sinst_env_in_sinsts_env)
      then show "T \<in> uinsts \<A>"
        unfolding \<A>_def uinsts.simps sinsts_SEnv T' by (rule imageI)
    qed
  qed
  moreover have "uinsts \<B> = {TEnv (Env (fmupd x (B \<rightarrow> B) fmempty) \<rho>) |B. valid_ty B}"
  proof -
    have "E \<in> epinsts_free (fmupd x (SFun (SBnd 0) (SBnd 0)) fmempty) \<rho> \<longleftrightarrow>
        (\<exists>B. valid_ty B \<and> E = Env (fmupd x (B \<rightarrow> B) fmempty) \<rho>)" for E
    proof
      assume E: "E \<in> epinsts_free (fmupd x (SFun (SBnd 0) (SBnd 0)) fmempty) \<rho>"
      have "fmlookup (fmupd x (SFun (SBnd 0) (SBnd 0)) fmempty) x = Some (SFun (SBnd 0) (SBnd 0))"
        by simp
      with E obtain A where A: "elookup E x = Some A" "A \<in> sinsts (SFun (SBnd 0) (SBnd 0))"
        unfolding epinsts_free_def by blast
      then obtain \<phi> where \<phi>: "valid_inst \<phi>" and A\<phi>: "A = sinst \<phi> (SFun (SBnd 0) (SBnd 0))"
        by (auto simp: sinsts_def simp del: split_paired_Ex)
      let ?B = "fst \<phi> 0"
      have B: "valid_ty ?B" "A = ?B \<rightarrow> ?B"
        using \<phi> A\<phi> by (simp_all add: valid_instD)
      have "E = Env (fmupd x (?B \<rightarrow> ?B) fmempty) \<rho>"
      proof (rule env_eqI)
        show "erow E = erow (Env (fmupd x (?B \<rightarrow> ?B) fmempty) \<rho>)"
          using E by (simp add: epinsts_free_def)
        fix y
        show "elookup E y = elookup (Env (fmupd x (?B \<rightarrow> ?B) fmempty) \<rho>) y"
        proof (cases "y = x")
          case True
          with A B show ?thesis by simp
        next
          case False
          then have "y |\<notin>| edom E"
            using E by (simp add: epinsts_free_def)
          with False show ?thesis by (simp add: elookup_None_iff)
        qed
      qed
      with B(1) show "\<exists>B. valid_ty B \<and> E = Env (fmupd x (B \<rightarrow> B) fmempty) \<rho>" by blast
    next
      assume "\<exists>B. valid_ty B \<and> E = Env (fmupd x (B \<rightarrow> B) fmempty) \<rho>"
      then obtain B where B: "valid_ty B" and E: "E = Env (fmupd x (B \<rightarrow> B) fmempty) \<rho>" by blast
      have "sinst (tsingle 0 B) (SFun (SBnd 0) (SBnd 0)) \<in> sinsts (SFun (SBnd 0) (SBnd 0))"
        by (rule sinst_in_sinsts[OF valid_inst_tsingle[OF B]])
      then have "B \<rightarrow> B \<in> sinsts (SFun (SBnd 0) (SBnd 0))"
        by (simp add: tsingle_def)
      then show "E \<in> epinsts_free (fmupd x (SFun (SBnd 0) (SBnd 0)) fmempty) \<rho>"
        using E by (auto simp: epinsts_free_def)
    qed
    then show ?thesis
      unfolding \<B>_def by (auto simp: image_iff)
  qed
  ultimately have "uinsts \<A> = uinsts \<B>" by simp
  then show "\<A> \<preceq> \<B>" and "\<B> \<preceq> \<A>"
    by (simp_all add: gen_inst_def)
  show "\<A> \<noteq> \<B>"
    by (simp add: \<A>_def \<B>_def)
qed

subsection \<open>Lemma 1\<close>

lemma gen_inst_refl [simp]: "\<A> \<preceq> \<A>"
  by (simp add: gen_inst_def)

lemma gen_inst_trans [trans]: "\<A> \<preceq> \<B> \<Longrightarrow> \<B> \<preceq> \<C> \<Longrightarrow> \<A> \<preceq> \<C>"
  by (auto simp: gen_inst_def)

lemmas Lemma_1 = gen_inst_refl gen_inst_trans

subsection \<open>Lemma 2\<close>

text \<open>A type substitution preserves the generic instance relation between general polytypes
  and between well-formed environment polytypes (note G20: pairs of different classes are not
  needed).  For an instance \<open>A\<close> of \<open>\<tau>\<theta>\<close>, the bound variables of both kinds of \<open>\<tau>\<close> are first
  instantiated by fresh variables (a fresh environment type variable with the prohibited
  variables of the bound one), which a changed substitution then maps as \<open>A\<close> requires
  (\<open>sinsts_ssubst_fresh\<close>): this is the renaming of the bound variables apart from \<open>var(\<theta>)\<close> in
  the paper's proof (note H8).\<close>

lemma valid_subst_sover:
  assumes \<theta>: "valid_subst \<theta>" and \<psi>: "valid_inst \<psi>" and S: "finite S"
  shows "valid_subst (sover \<psi> S \<theta>)"
proof -
  have "sdom (sover \<psi> S \<theta>) \<subseteq> sdom \<theta> \<union> S"
    by (auto simp: sdom_def sover_def)
  moreover have "finite (sdom \<theta> \<union> S)" using \<theta> S by (simp add: valid_substD(5))
  ultimately have "finite (sdom (sover \<psi> S \<theta>))" by (rule finite_subset)
  then show ?thesis
    using \<theta> \<psi> by (simp add: valid_subst_def valid_inst_def)
qed

lemma sinsts_ssubst_fresh:
  assumes \<theta>: "valid_subst \<theta>" and A: "A \<in> sinsts (ssubst \<theta> \<tau>)" and X: "finite X"
  obtains \<theta>' B where "valid_subst \<theta>'" and "B \<in> sinsts \<tau>" and "A = tsubst \<theta>' B"
    and "\<And>v. v \<in> X \<Longrightarrow> vimg \<theta>' v = vimg \<theta> v"
proof -
  from A obtain \<phi> where \<phi>: "valid_inst \<phi>" and A_eq: "A = sinst \<phi> (ssubst \<theta> \<tau>)"
    by (auto simp: sinsts_def simp del: split_paired_Ex)
  define Y where "Y = X \<union> Ftv \<tau>"
  have finY: "finite Y" using X by (simp add: Y_def)
  define a where "a i = fresh_tvar {\<alpha>. Inl \<alpha> \<in> Y} i" for i
  define b where "b = fresh_ev {\<rho>. Inr \<rho> \<in> Y} 0"
  have aY: "Inl (a i) \<notin> Y" for i
    using fresh_tvar_notin[of "{\<alpha>. Inl \<alpha> \<in> Y}" i] finY by (simp add: a_def)
  have bY: "Inr (b \<rho>) \<notin> Y" for \<rho>
    using fresh_ev_notin[of "{\<rho>. Inr \<rho> \<in> Y}" 0 \<rho>] finY by (simp add: b_def)
  have inja: "inj a" unfolding a_def by (rule inj_fresh_tvar)
  have injb: "inj b" by (rule injI) (simp add: b_def)
  have pb: "pvar (b \<rho>) = pvar \<rho>" for \<rho> by (simp add: b_def)
  define \<psi> where "\<psi> = (\<lambda>\<beta>. if \<beta> \<in> range a then fst \<phi> (inv a \<beta>) else TVar \<beta>,
    \<lambda>\<rho>'. if \<rho>' \<in> range b then snd \<phi> (inv b \<rho>') else Env fmempty \<rho>')"
  have \<psi>a: "fst \<psi> (a i) = fst \<phi> i" for i using inja by (simp add: \<psi>_def)
  have \<psi>b: "snd \<psi> (b \<rho>) = snd \<phi> \<rho>" for \<rho> using injb by (simp add: \<psi>_def)
  have v\<psi>: "valid_inst \<psi>"
  proof -
    have "valid_ty (fst \<psi> \<beta>)" for \<beta> using \<phi> by (simp add: \<psi>_def valid_instD)
    moreover have "valid_env (snd \<psi> \<rho>') \<and> edom (snd \<psi> \<rho>') |\<inter>| pvar \<rho>' = {||} \<and>
        pvar \<rho>' |\<subseteq>| pvar (erow (snd \<psi> \<rho>'))" for \<rho>'
    proof (cases "\<rho>' \<in> range b")
      case True
      then obtain \<rho> where \<rho>: "\<rho>' = b \<rho>" by blast
      show ?thesis unfolding \<rho> \<psi>b pb using \<phi> by (simp add: valid_instD)
    next
      case False
      then show ?thesis by (simp add: \<psi>_def)
    qed
    ultimately show ?thesis by (simp add: valid_inst_def)
  qed
  define S :: "(tvar + evar) set" where "S = Inl ` a ` {i. Inl i \<in> Btv \<tau>} \<union> Inr ` b ` {\<rho>. Inr \<rho> \<in> Btv \<tau>}"
  have finS: "finite S" by (simp add: S_def)
  define \<theta>' where "\<theta>' = sover \<psi> S \<theta>"
  have v': "valid_subst \<theta>'"
    unfolding \<theta>'_def using \<theta> v\<psi> finS by (rule valid_subst_sover)
  let ?\<phi>f = "(\<lambda>i. TVar (a i), \<lambda>\<rho>. Env fmempty (b \<rho>))"
  have v\<phi>f: "valid_inst ?\<phi>f" by (simp add: valid_inst_def pb)
  let ?B = "sinst ?\<phi>f \<tau>"
  have B: "?B \<in> sinsts \<tau>" using v\<phi>f by (rule sinst_in_sinsts)
  have SY: "v \<notin> S" if "v \<in> Y" for v
    using that aY bY by (auto simp: S_def)
  have agree: "vimg \<theta>' v = vimg \<theta> v" if "v \<in> Y" for v
    using SY[OF that] by (cases v) (simp_all add: \<theta>'_def)
  have "tsubst \<theta>' ?B = sinst (?\<phi>f \<circ>\<^sub>s \<theta>') (ssubst \<theta>' \<tau>)"
    by (rule sinst_ssubst[symmetric])
  also have "ssubst \<theta>' \<tau> = ssubst \<theta> \<tau>"
    by (rule ssubst_cong) (simp add: sagree_vimg agree Y_def)
  also have "sinst (?\<phi>f \<circ>\<^sub>s \<theta>') (ssubst \<theta> \<tau>) = sinst \<phi> (ssubst \<theta> \<tau>)"
  proof (rule sinst_cong)
    fix v
    assume "v \<in> Btv (ssubst \<theta> \<tau>)"
    then have v: "v \<in> Btv \<tau>" using Btv_ssubst_subset by blast
    show "vimg (?\<phi>f \<circ>\<^sub>s \<theta>') v = vimg \<phi> v"
    proof (cases v)
      case (Inl i)
      then have "Inl (a i) \<in> S" using v by (auto simp: S_def)
      then show ?thesis using Inl by (simp add: \<theta>'_def \<psi>a)
    next
      case (Inr \<rho>)
      then have "Inr (b \<rho>) \<in> S" using v by (auto simp: S_def)
      then show ?thesis using Inr by (simp add: \<theta>'_def \<psi>b)
    qed
  qed
  finally have "A = tsubst \<theta>' ?B" using A_eq by simp
  moreover have "vimg \<theta>' v = vimg \<theta> v" if "v \<in> X" for v
    using that by (intro agree) (simp add: Y_def)
  ultimately show ?thesis using that v' B by blast
qed

theorem Lemma_2_gen:
  assumes le: "UGen \<sigma> \<preceq> UGen \<tau>" and \<theta>: "valid_subst \<theta>"
  shows "UGen (ssubst \<theta> \<sigma>) \<preceq> UGen (ssubst \<theta> \<tau>)"
  unfolding gen_inst_def uinsts.simps
proof
  fix A
  assume A0: "A \<in> sinsts (ssubst \<theta> \<tau>)"
  obtain \<theta>' B where v: "valid_subst \<theta>'" and B: "B \<in> sinsts \<tau>" and A: "A = tsubst \<theta>' B"
    and agree: "\<And>v. v \<in> Ftv \<sigma> \<Longrightarrow> vimg \<theta>' v = vimg \<theta> v"
    using sinsts_ssubst_fresh[OF \<theta> A0 finite_Ftv[of \<sigma>]] by blast
  have "B \<in> sinsts \<sigma>" using B le by (auto simp: gen_inst_def)
  then obtain \<psi> where \<psi>: "valid_inst \<psi>" and B\<psi>: "B = sinst \<psi> \<sigma>"
    by (auto simp: sinsts_def simp del: split_paired_Ex)
  have "A = sinst (\<psi> \<circ>\<^sub>s \<theta>') (ssubst \<theta>' \<sigma>)"
    using A B\<psi> by (simp add: sinst_ssubst)
  also have "ssubst \<theta>' \<sigma> = ssubst \<theta> \<sigma>"
    by (rule ssubst_cong) (simp add: sagree_vimg agree)
  finally have "A = sinst (\<psi> \<circ>\<^sub>s \<theta>') (ssubst \<theta> \<sigma>)" .
  moreover have "valid_inst (\<psi> \<circ>\<^sub>s \<theta>')" using \<psi> v by (rule valid_inst_scomp)
  ultimately show "A \<in> sinsts (ssubst \<theta> \<sigma>)" by (simp add: sinst_in_sinsts)
qed


text \<open>Environment polytypes with free tails, as in part 1: the tails and the bound variables are
  the same.\<close>

lemma gen_inst_UEnv_PFree:
  assumes "UEnv (EP m (PFree \<rho>)) \<preceq> UEnv (EP m' (PFree \<rho>'))"
  shows "\<rho>' = \<rho>" and "fmdom m = fmdom m'"
proof -
  have E: "Env (fmmap (sinst id_subst) m') \<rho>' \<in> epinsts_free m' \<rho>'" by (rule epinsts_free_nonempty)
  with assms have "Env (fmmap (sinst id_subst) m') \<rho>' \<in> epinsts_free m \<rho>"
    by (auto simp: gen_inst_def)
  with E show "\<rho>' = \<rho>" and "fmdom m = fmdom m'"
    by (simp_all add: epinsts_free_def)
qed

lemma Lemma_2_env_PFree:
  assumes le: "UEnv (EP m (PFree \<rho>)) \<preceq> UEnv (EP m' (PFree \<rho>'))" and \<theta>: "valid_subst \<theta>"
  shows "UEnv (epsubst \<theta> (EP m (PFree \<rho>))) \<preceq> UEnv (epsubst \<theta> (EP m' (PFree \<rho>')))"
proof -
  have \<rho>: "\<rho>' = \<rho>" and dom: "fmdom m = fmdom m'"
    using gen_inst_UEnv_PFree[OF le] by simp_all
  have bind: "UGen \<sigma> \<preceq> UGen \<tau>" if "fmlookup m x = Some \<sigma>" "fmlookup m' x = Some \<tau>" for x \<sigma> \<tau>
    using le[unfolded \<rho>] Definition_18_cond3[OF dom] that by blast
  let ?n = "\<lambda>k. fmmap (ssubst \<theta>) k ++\<^sub>f fmmap smono (ebinds (snd \<theta> \<rho>))"
  have "UEnv (EP (?n m) (PFree (erow (snd \<theta> \<rho>)))) \<preceq> UEnv (EP (?n m') (PFree (erow (snd \<theta> \<rho>))))"
  proof (rule Definition_18_cond3[THEN iffD2])
    show "fmdom (?n m) = fmdom (?n m')" using dom by simp
    show "\<forall>x \<sigma> \<tau>. fmlookup (?n m) x = Some \<sigma> \<longrightarrow> fmlookup (?n m') x = Some \<tau> \<longrightarrow> UGen \<sigma> \<preceq> UGen \<tau>"
    proof (intro allI impI)
      fix x \<sigma> \<tau>
      assume \<sigma>: "fmlookup (?n m) x = Some \<sigma>" and \<tau>: "fmlookup (?n m') x = Some \<tau>"
      show "UGen \<sigma> \<preceq> UGen \<tau>"
      proof (cases "x |\<in>| edom (snd \<theta> \<rho>)")
        case True
        with \<sigma> \<tau> show ?thesis by auto
      next
        case False
        with \<sigma> obtain \<sigma>0 where \<sigma>0: "fmlookup m x = Some \<sigma>0" "\<sigma> = ssubst \<theta> \<sigma>0" by auto
        from False \<tau> obtain \<tau>0 where \<tau>0: "fmlookup m' x = Some \<tau>0" "\<tau> = ssubst \<theta> \<tau>0" by auto
        have "UGen (ssubst \<theta> \<sigma>0) \<preceq> UGen (ssubst \<theta> \<tau>0)"
          using bind[OF \<sigma>0(1) \<tau>0(1)] \<theta> by (rule Lemma_2_gen)
        with \<sigma>0(2) \<tau>0(2) show ?thesis by simp
      qed
    qed
  qed
  then show ?thesis using \<rho> by simp
qed

text \<open>Case 4 of the proof (note H8): the left-hand side has a quantified tail.  The
  substitution does not change the quantified tail, and it maps the tail of the right-hand side
  to an environment monotype that binds no variable of \<open>PVar(\<rho>)\<close> and whose tail has at least the
  prohibited variables of \<open>\<rho>\<close>.\<close>

lemma eptsbinds_disj:
  assumes \<theta>: "valid_subst \<theta>" and X: "X |\<subseteq>| eptpvar T"
  shows "edom (eptsbinds \<theta> T) |\<inter>| X = {||}" and "X |\<subseteq>| eptpvar (eptstail \<theta> T)"
proof -
  show "edom (eptsbinds \<theta> T) |\<inter>| X = {||}"
  proof (cases T)
    case (PFree \<rho>)
    have "edom (snd \<theta> \<rho>) |\<inter>| pvar \<rho> = {||}" using \<theta> by (rule valid_substD)
    then show ?thesis using X PFree by auto
  qed simp
  show "X |\<subseteq>| eptpvar (eptstail \<theta> T)"
  proof (cases T)
    case (PFree \<rho>)
    have "pvar \<rho> |\<subseteq>| pvar (erow (snd \<theta> \<rho>))" using \<theta> by (rule valid_substD)
    then show ?thesis using X PFree by auto
  qed (use X in simp)
qed

lemma Lemma_2_env_PAll:
  assumes le: "UEnv (EP m (PAll X)) \<preceq> UEnv (EP m' T')" and \<theta>: "valid_subst \<theta>"
    and v: "valid_ep (EP m (PAll X))" and v': "valid_ep (EP m' T')"
  shows "UEnv (epsubst \<theta> (EP m (PAll X))) \<preceq> UEnv (epsubst \<theta> (EP m' T'))"
proof -
  have c: "fmdom m |\<subseteq>| fmdom m'" "(fmdom m' |-| fmdom m) |\<inter>| X = {||}" "X |\<subseteq>| eptpvar T'"
    and bind: "\<And>x \<sigma> \<tau>. fmlookup m x = Some \<sigma> \<Longrightarrow> fmlookup m' x = Some \<tau> \<Longrightarrow> UGen \<sigma> \<preceq> UGen \<tau>"
    using le Definition_18_cond3_PAll[OF v v'] by blast+
  have dX: "fmdom m |\<subseteq>| X" using v by simp
  let ?m = "fmmap (ssubst \<theta>) m"
  let ?m'' = "fmmap (ssubst \<theta>) m' ++\<^sub>f fmmap smono (ebinds (eptsbinds \<theta> T'))"
  let ?T'' = "eptstail \<theta> T'"
  have l: "epsubst \<theta> (EP m (PAll X)) = EP ?m (PAll X)" by simp
  have r: "epsubst \<theta> (EP m' T') = EP ?m'' ?T''" by simp
  have vl: "valid_ep (EP ?m (PAll X))" using valid_epsubst[OF \<theta> v] l by simp
  have vr: "valid_ep (EP ?m'' ?T'')" using valid_epsubst[OF \<theta> v'] r by simp
  have disj: "edom (eptsbinds \<theta> T') |\<inter>| X = {||}" and XT: "X |\<subseteq>| eptpvar ?T''"
    using eptsbinds_disj[OF \<theta> c(3)] by simp_all
  have "UEnv (EP ?m (PAll X)) \<preceq> UEnv (EP ?m'' ?T'')"
  proof (rule Definition_18_cond3_PAll[OF vl vr, THEN iffD2], intro conjI allI impI)
    show "fmdom ?m |\<subseteq>| fmdom ?m''" using c(1) by auto
    show "(fmdom ?m'' |-| fmdom ?m) |\<inter>| X = {||}" using c(2) disj by auto
    show "X |\<subseteq>| eptpvar ?T''" by (rule XT)
    fix x \<sigma>' \<tau>'
    assume \<sigma>': "fmlookup ?m x = Some \<sigma>'" and \<tau>': "fmlookup ?m'' x = Some \<tau>'"
    from \<sigma>' obtain \<sigma> where \<sigma>: "fmlookup m x = Some \<sigma>" and \<sigma>'_eq: "\<sigma>' = ssubst \<theta> \<sigma>" by auto
    have "x |\<in>| X" using dX \<sigma> by (auto intro: fmdomI)
    then have "x |\<notin>| edom (eptsbinds \<theta> T')" using disj by blast
    with \<tau>' obtain \<tau> where \<tau>: "fmlookup m' x = Some \<tau>" and \<tau>'_eq: "\<tau>' = ssubst \<theta> \<tau>" by auto
    show "UGen \<sigma>' \<preceq> UGen \<tau>'"
      unfolding \<sigma>'_eq \<tau>'_eq using bind[OF \<sigma> \<tau>] \<theta> by (rule Lemma_2_gen)
  qed
  then show ?thesis unfolding l r .
qed

theorem Lemma_2_env:
  assumes le: "UEnv \<Gamma> \<preceq> UEnv \<Gamma>'" and \<theta>: "valid_subst \<theta>" and v: "valid_ep \<Gamma>" and v': "valid_ep \<Gamma>'"
  shows "UEnv (epsubst \<theta> \<Gamma>) \<preceq> UEnv (epsubst \<theta> \<Gamma>')"
proof -
  obtain m T where \<Gamma>: "\<Gamma> = EP m T" by (cases \<Gamma>)
  obtain m' T' where \<Gamma>': "\<Gamma>' = EP m' T'" by (cases \<Gamma>')
  show ?thesis
  proof (cases T)
    case (PFree \<rho>)
    show ?thesis
    proof (cases T')
      case (PFree \<rho>')
      have le': "UEnv (EP m (PFree \<rho>)) \<preceq> UEnv (EP m' (PFree \<rho>'))"
        using le \<Gamma> \<Gamma>' \<open>T = PFree \<rho>\<close> PFree by simp
      show ?thesis using Lemma_2_env_PFree[OF le' \<theta>] \<Gamma> \<Gamma>' \<open>T = PFree \<rho>\<close> PFree by simp
    next
      case (PAll Y)
      then have False using le \<Gamma> \<Gamma>' \<open>T = PFree \<rho>\<close> not_gen_inst_PFree_PAll by simp
      then show ?thesis ..
    qed
  next
    case (PAll X)
    have le': "UEnv (EP m (PAll X)) \<preceq> UEnv (EP m' T')" using le \<Gamma> \<Gamma>' PAll by simp
    have vl: "valid_ep (EP m (PAll X))" using v \<Gamma> PAll by simp
    have vr: "valid_ep (EP m' T')" using v' \<Gamma>' by simp
    show ?thesis using Lemma_2_env_PAll[OF le' \<theta> vl vr] \<Gamma> \<Gamma>' PAll by simp
  qed
qed

lemmas Lemma_2 = Lemma_2_gen Lemma_2_env

end
