theory Types
  imports Untyped_Syntax "HOL-Library.Finite_Map" "HOL-Library.Countable" "HOL-Library.Infinite_Set"
begin

section \<open>Types of \<open>\<lambda>\<^sub>e\<^sub>n\<^sub>v\<^sup>\<rightarrow>\<close> (Section 4.1)\<close>

text \<open>
  Definition 2.1 [Types], Definition 2.2 [Free Type Variable] and Definition 2.3
  [Length of Type] of \<^verbatim>\<open>md-restructured/4-1.md\<close>.  Definition 2.1 is the type part of the
  original Definition 2.1; its raw-term part is Definition 2.0.1 (theory \<open>Untyped_Syntax\<close>).
\<close>

subsection \<open>Type variables, environment type variables and \<open>PVar\<close>\<close>

text \<open>
  Type variables are natural numbers.  An environment type variable \<open>\<rho>\<^sub>X\<close> is represented as
  \<open>EVar X n\<close>: \<open>X = PVar(\<rho>)\<close> is its finite set of prohibited variables, and \<open>n\<close> distinguishes
  environment type variables with the same prohibited variables (\<^verbatim>\<open>PLAN.md\<close>, 2.6).  This is a
  model of the assumptions of Definition 2.1: both sets are countable, and \<open>PVar\<^sup>-\<^sup>1(X)\<close> is
  infinite for every finite \<open>X\<close> (\<open>pvar_inverse_infinite\<close>).  The Quickcheck plugins are
  disabled for \<open>evar\<close>, as for \<open>trm\<close> (theory \<open>Untyped_Syntax\<close>).
\<close>

type_synonym tvar = nat

datatype (plugins del: "quickcheck") evar = EVar "var fset" nat

primrec pvar :: "evar \<Rightarrow> var fset" where
  "pvar (EVar X n) = X"

instance evar :: countable
  by countable_datatype

lemma pvar_inverse_infinite: "infinite {\<rho>. pvar \<rho> = X}"
proof -
  have "range (EVar X) \<subseteq> {\<rho>. pvar \<rho> = X}" by auto
  moreover have "infinite (range (EVar X))"
    by (rule range_inj_infinite) (simp add: inj_def)
  ultimately show ?thesis by (rule infinite_super)
qed

subsection \<open>Environment types and types\<close>

text \<open>
  Types \<open>A ::= \<alpha> | E | A \<rightarrow> B\<close> and environment types \<open>E ::= {x\<^sub>1:A\<^sub>1}\<cdots>{x\<^sub>m:A\<^sub>m}\<rho>\<close> are two
  mutually recursive datatypes.  The environment type \<open>{x\<^sub>1:A\<^sub>1}\<cdots>{x\<^sub>m:A\<^sub>m}\<rho>\<close> is \<open>Env m \<rho>\<close>,
  where the finite map \<open>m\<close> sends \<open>x\<^sub>i\<close> to \<open>A\<^sub>i\<close>.  With a finite map the variables
  \<open>x\<^sub>1, \<dots>, x\<^sub>m\<close> are distinct automatically, and environment types that differ only in
  the order of their bindings are equal (\<open>env_ext_commute\<close>), as Definition 2.1 requires.
  The adequacy of this representation is shown at the end of this theory.
\<close>

datatype ty = TVar tvar | TEnv envty | TFun ty ty (infixr "\<rightarrow>" 60)
and envty = Env "(var, ty) fmap" evar

text \<open>\<open>dom(E)\<close>, the row variable of \<open>E\<close>, and the type bound to a variable in \<open>E\<close>.\<close>

primrec edom :: "envty \<Rightarrow> var fset" where
  "edom (Env m \<rho>) = fmdom m"

primrec erow :: "envty \<Rightarrow> evar" where
  "erow (Env m \<rho>) = \<rho>"

primrec elookup :: "envty \<Rightarrow> var \<Rightarrow> ty option" where
  "elookup (Env m \<rho>) = fmlookup m"

text \<open>\<open>\<lbrace>x : A\<rbrace> E\<close> is the environment type \<open>{x:A}E\<close>.  The paper writes \<open>{x:A}E\<close> only when
  \<open>x\<close> is not bound in \<open>E\<close>; this is part of the validity condition \<open>valid_ext\<close> below.\<close>

primrec env_ext :: "var \<Rightarrow> ty \<Rightarrow> envty \<Rightarrow> envty" ("\<lbrace>_ : _\<rbrace> _" [0, 0, 91] 91) where
  "\<lbrace>x : A\<rbrace> (Env m \<rho>) = Env (fmupd x A m) \<rho>"

lemma edom_ext [simp]: "edom (\<lbrace>x : A\<rbrace> E) = finsert x (edom E)"
  by (cases E) simp

lemma erow_ext [simp]: "erow (\<lbrace>x : A\<rbrace> E) = erow E"
  by (cases E) simp

lemma elookup_ext [simp]: "elookup (\<lbrace>x : A\<rbrace> E) y = (if x = y then Some A else elookup E y)"
  by (cases E) simp

lemma env_eqI: "erow E = erow E' \<Longrightarrow> (\<And>x. elookup E x = elookup E' x) \<Longrightarrow> E = E'"
  by (cases E; cases E') (auto intro: fmap_ext)

text \<open>Definition 2.1: environment types are not distinguished by the order of bindings.\<close>

lemma env_ext_commute: "x \<noteq> y \<Longrightarrow> \<lbrace>x : A\<rbrace> \<lbrace>y : B\<rbrace> E = \<lbrace>y : B\<rbrace> \<lbrace>x : A\<rbrace> E"
  by (cases E) (simp add: fmupd_reorder_neq)

subsection \<open>Validity, and the set \<open>Type\<close>\<close>

text \<open>
  The remaining condition of Definition 2.1, \<open>{x\<^sub>1, \<dots>, x\<^sub>m} \<subseteq> PVar(\<rho>)\<close>, is expressed by a
  validity predicate.  A type is valid if every environment type occurring in it satisfies the
  condition.  \<open>Type\<close> is the set of valid types.
\<close>

primrec valid_ty :: "ty \<Rightarrow> bool" and valid_env :: "envty \<Rightarrow> bool" where
  "valid_ty (TVar \<alpha>) = True"
| "valid_ty (TEnv E) = valid_env E"
| "valid_ty (A \<rightarrow> B) = (valid_ty A \<and> valid_ty B)"
| "valid_env (Env m \<rho>) = (fmdom m |\<subseteq>| pvar \<rho> \<and> fmpred (\<lambda>_ b. b) (fmmap valid_ty m))"

definition Type :: "ty set" where
  "Type = {A. valid_ty A}"

lemmas Definition_2_1 = ty.distinct envty.inject valid_ty.simps valid_env.simps Type_def

lemma valid_env_iff:
  "valid_env (Env m \<rho>) \<longleftrightarrow> fmdom m |\<subseteq>| pvar \<rho> \<and> (\<forall>x A. fmlookup m x = Some A \<longrightarrow> valid_ty A)"
  by (auto simp: fmpred_iff)

text \<open>From now on \<open>valid_env_iff\<close> is the simplification rule for \<open>valid_env\<close>.\<close>

declare valid_env.simps [simp del]
declare valid_env_iff [simp]

lemma valid_env_ext:
  assumes "x |\<notin>| edom E"
  shows "valid_env (\<lbrace>x : A\<rbrace> E) \<longleftrightarrow> x |\<in>| pvar (erow E) \<and> valid_ty A \<and> valid_env E"
proof (cases E)
  case (Env m \<rho>)
  with assms have none: "fmlookup m x = None" by (simp add: fmdom_notD)
  show ?thesis
  proof
    assume v: "valid_env (\<lbrace>x : A\<rbrace> E)"
    from Env v have dom: "finsert x (fmdom m) |\<subseteq>| pvar \<rho>"
      and val: "\<forall>y B. fmlookup (fmupd x A m) y = Some B \<longrightarrow> valid_ty B"
      by (simp_all del: fmupd_lookup)
    have "valid_ty A" using val[rule_format, of x A] by simp
    moreover have "valid_ty B" if "fmlookup m y = Some B" for y B
      using val[rule_format, of y B] that none by (cases "x = y") simp_all
    ultimately show "x |\<in>| pvar (erow E) \<and> valid_ty A \<and> valid_env E"
      using dom Env by auto
  next
    assume "x |\<in>| pvar (erow E) \<and> valid_ty A \<and> valid_env E"
    then show "valid_env (\<lbrace>x : A\<rbrace> E)"
      using Env by auto
  qed
qed

text \<open>\<open>valid_ext x A E\<close> says that \<open>{x:A}E\<close> is a valid environment type: \<open>x\<close> is not bound in
  \<open>E\<close> (the variables are distinct), and \<open>{x:A}E\<close> satisfies the condition of Definition 2.1.\<close>

definition valid_ext :: "var \<Rightarrow> ty \<Rightarrow> envty \<Rightarrow> bool" where
  "valid_ext x A E \<longleftrightarrow> x |\<notin>| edom E \<and> valid_env (\<lbrace>x : A\<rbrace> E)"

lemma valid_ext_iff:
  "valid_ext x A E \<longleftrightarrow> x |\<notin>| edom E \<and> x |\<in>| pvar (erow E) \<and> valid_ty A \<and> valid_env E"
  unfolding valid_ext_def using valid_env_ext by blast

subsection \<open>Removing a binding\<close>

primrec env_drop :: "var \<Rightarrow> envty \<Rightarrow> envty" where
  "env_drop x (Env m \<rho>) = Env (fmdrop x m) \<rho>"

lemma edom_drop [simp]: "edom (env_drop x E) = edom E |-| {|x|}"
  by (cases E) simp

lemma erow_drop [simp]: "erow (env_drop x E) = erow E"
  by (cases E) simp

lemma elookup_drop [simp]: "elookup (env_drop x E) y = (if y = x then None else elookup E y)"
  by (cases E) simp

lemma env_ext_drop: "elookup E x = Some A \<Longrightarrow> \<lbrace>x : A\<rbrace> (env_drop x E) = E"
  by (rule env_eqI) auto

lemma valid_env_drop: "valid_env E \<Longrightarrow> valid_env (env_drop x E)"
  by (cases E) (auto split: if_splits)

subsection \<open>Definition 2.2: free type variables\<close>

text \<open>
  \<open>ftv(A)\<close> is the set of type variables (\<open>Inl \<alpha>\<close>) and environment type variables (\<open>Inr \<rho>\<close>)
  occurring in \<open>A\<close>.  Types have no binders, so every type variable occurring in a type is
  free.
\<close>

primrec ftv :: "ty \<Rightarrow> (tvar + evar) set" and ftv_env :: "envty \<Rightarrow> (tvar + evar) set" where
  "ftv (TVar \<alpha>) = {Inl \<alpha>}"
| "ftv (TEnv E) = ftv_env E"
| "ftv (A \<rightarrow> B) = ftv A \<union> ftv B"
| "ftv_env (Env m \<rho>) = insert (Inr \<rho>) (\<Union> (fset (fmran (fmmap ftv m))))"

lemmas Definition_2_2 = ftv.simps ftv_env.simps

subsection \<open>Definition 2.3: length of types\<close>

text \<open>\<open>length({x\<^sub>1:A\<^sub>1}\<cdots>{x\<^sub>n:A\<^sub>n}\<rho>) = length(A\<^sub>1) + \<dots> + length(A\<^sub>n) + 2\<close>: the sum is taken
  over the domain of the finite map (\<open>env_length_env_of\<close> below restates it for a list of
  bindings).\<close>

primrec ty_length :: "ty \<Rightarrow> nat" and env_length :: "envty \<Rightarrow> nat" where
  "ty_length (TVar \<alpha>) = 1"
| "ty_length (TEnv E) = env_length E"
| "ty_length (A \<rightarrow> B) = ty_length A + ty_length B + 1"
| "env_length (Env m \<rho>) = (\<Sum>x \<in> fset (fmdom m). the (fmlookup (fmmap ty_length m) x)) + 2"

lemmas Definition_2_3 = ty_length.simps env_length.simps

subsection \<open>Adequacy of the representation of environment types\<close>

text \<open>
  \<open>env_of [(x\<^sub>1, A\<^sub>1), \<dots>, (x\<^sub>m, A\<^sub>m)] \<rho>\<close> is the environment type \<open>{x\<^sub>1:A\<^sub>1}\<cdots>{x\<^sub>m:A\<^sub>m}\<rho>\<close>
  written as in the paper.  Every environment type has this form with distinct \<open>x\<^sub>i\<close>
  (\<open>env_of_exists\<close>).  For distinct \<open>x\<^sub>i\<close>, the validity condition, \<open>dom\<close>, \<open>ftv\<close> and the
  length are those of Definitions 2.1--2.3 written for the list of bindings.
\<close>


fun env_of :: "(var \<times> ty) list \<Rightarrow> evar \<Rightarrow> envty" where
  "env_of [] \<rho> = Env fmempty \<rho>"
| "env_of ((x, A) # bs) \<rho> = \<lbrace>x : A\<rbrace> (env_of bs \<rho>)"

lemma edom_env_of: "fset (edom (env_of bs \<rho>)) = fst ` set bs"
  by (induction bs \<rho> rule: env_of.induct) auto

lemma erow_env_of [simp]: "erow (env_of bs \<rho>) = \<rho>"
  by (induction bs \<rho> rule: env_of.induct) auto

lemma elookup_env_of: "elookup (env_of bs \<rho>) x = map_of bs x"
  by (induction bs \<rho> rule: env_of.induct) auto

lemma notin_edom_env_of: "x \<notin> fst ` set bs \<Longrightarrow> x |\<notin>| edom (env_of bs \<rho>)"
  using edom_env_of[of bs \<rho>] by auto

lemma env_of_exists: "\<exists>bs. distinct (map fst bs) \<and> E = env_of bs (erow E)"
proof (cases E)
  case (Env m \<rho>)
  have "\<exists>bs. distinct (map fst bs) \<and> Env m \<rho> = env_of bs \<rho>"
  proof (induction m rule: fmap_induct)
    case fmempty
    show ?case by (rule exI[of _ "[]"]) simp
  next
    case (fmupd x y m)
    then obtain bs where bs: "distinct (map fst bs)" "Env m \<rho> = env_of bs \<rho>" by blast
    have "edom (env_of bs \<rho>) = fmdom m" by (simp add: bs(2)[symmetric])
    then have "x \<notin> fst ` set bs"
      using fmupd.hyps edom_env_of[of bs \<rho>] by (auto dest: fmdom_notI)
    then have "distinct (map fst ((x, y) # bs))" using bs(1) by simp
    moreover have "Env (fmupd x y m) \<rho> = env_of ((x, y) # bs) \<rho>"
      by (simp add: bs(2)[symmetric])
    ultimately show ?case by blast
  qed
  then show ?thesis using Env by simp
qed

text \<open>Conversely, two environment types written as in the paper are equal exactly when they
  have the same row variable and the same set of bindings.  So the representation identifies
  environment types up to the order of their bindings, and nothing more.\<close>

lemma env_of_eq_iff:
  assumes "distinct (map fst bs)" and "distinct (map fst bs')"
  shows "env_of bs \<rho> = env_of bs' \<rho>' \<longleftrightarrow> \<rho> = \<rho>' \<and> set bs = set bs'"
proof
  assume eq: "env_of bs \<rho> = env_of bs' \<rho>'"
  have "\<rho> = \<rho>'" using arg_cong[OF eq, of erow] by simp
  moreover have "map_of bs = map_of bs'"
  proof (rule ext)
    fix x
    show "map_of bs x = map_of bs' x"
      using arg_cong[OF eq, of "\<lambda>E. elookup E x"] by (simp add: elookup_env_of)
  qed
  then have "set bs = set bs'" using assms by (simp add: map_of_inject_set)
  ultimately show "\<rho> = \<rho>' \<and> set bs = set bs'" by simp
next
  assume "\<rho> = \<rho>' \<and> set bs = set bs'"
  then have "\<rho> = \<rho>'" and "map_of bs = map_of bs'"
    using assms by (simp_all add: map_of_inject_set)
  then show "env_of bs \<rho> = env_of bs' \<rho>'"
    by (auto intro!: env_eqI simp: elookup_env_of)
qed

lemma valid_env_env_of:
  "distinct (map fst bs) \<Longrightarrow>
    valid_env (env_of bs \<rho>) \<longleftrightarrow> fst ` set bs \<subseteq> fset (pvar \<rho>) \<and> (\<forall>(x, A) \<in> set bs. valid_ty A)"
proof (induction bs \<rho> rule: env_of.induct)
  case (1 \<rho>)
  then show ?case by simp
next
  case (2 x A bs \<rho>)
  then have "x |\<notin>| edom (env_of bs \<rho>)" by (simp add: notin_edom_env_of)
  then show ?case using 2 by (auto simp: valid_env_ext)
qed

lemma fmran_fmupd_new:
  assumes "fmlookup m x = None"
  shows "fset (fmran (fmupd x A m)) = insert A (fset (fmran m))"
proof (rule set_eqI)
  fix B
  have "B |\<in>| fmran (fmupd x A m) \<longleftrightarrow> (\<exists>z. fmlookup (fmupd x A m) z = Some B)"
    by (rule fmlookup_ran_iff)
  also have "\<dots> \<longleftrightarrow> B = A \<or> (\<exists>z. fmlookup m z = Some B)"
  proof
    assume "\<exists>z. fmlookup (fmupd x A m) z = Some B"
    then obtain z where "fmlookup (fmupd x A m) z = Some B" by blast
    then show "B = A \<or> (\<exists>z. fmlookup m z = Some B)" by (auto split: if_splits)
  next
    assume "B = A \<or> (\<exists>z. fmlookup m z = Some B)"
    then show "\<exists>z. fmlookup (fmupd x A m) z = Some B"
    proof
      assume "B = A"
      then show ?thesis by (intro exI[of _ x]) simp
    next
      assume "\<exists>z. fmlookup m z = Some B"
      then obtain z where z: "fmlookup m z = Some B" by blast
      with assms have "z \<noteq> x" by auto
      with z show ?thesis by (intro exI[of _ z]) simp
    qed
  qed
  also have "\<dots> \<longleftrightarrow> B \<in> insert A (fset (fmran m))"
    by (simp add: fmlookup_ran_iff)
  finally show "B \<in> fset (fmran (fmupd x A m)) \<longleftrightarrow> B \<in> insert A (fset (fmran m))" .
qed

lemma ftv_env_ext:
  assumes "x |\<notin>| edom E"
  shows "ftv_env (\<lbrace>x : A\<rbrace> E) = ftv A \<union> ftv_env E"
proof (cases E)
  case (Env m \<rho>)
  with assms have none: "fmlookup m x = None" by (simp add: fmdom_notD)
  show ?thesis using Env fmran_fmupd_new[OF none, of A] by auto
qed

lemma ftv_env_env_of:
  "distinct (map fst bs) \<Longrightarrow> ftv_env (env_of bs \<rho>) = insert (Inr \<rho>) (\<Union>(x, A) \<in> set bs. ftv A)"
proof (induction bs \<rho> rule: env_of.induct)
  case (1 \<rho>)
  then show ?case by simp
next
  case (2 x A bs \<rho>)
  then have "x |\<notin>| edom (env_of bs \<rho>)" by (simp add: notin_edom_env_of)
  then show ?case using 2 by (auto simp: ftv_env_ext)
qed

lemma env_length_ext:
  assumes "x |\<notin>| edom E"
  shows "env_length (\<lbrace>x : A\<rbrace> E) = ty_length A + env_length E"
proof (cases E)
  case (Env m \<rho>)
  with assms have x: "x \<notin> fset (fmdom m)" by simp
  have "(\<Sum>y \<in> fset (fmdom (fmupd x A m)). the (fmlookup (fmmap ty_length (fmupd x A m)) y))
      = ty_length A + (\<Sum>y \<in> fset (fmdom m). the (fmlookup (fmmap ty_length (fmupd x A m)) y))"
    using x by simp
  also have "(\<Sum>y \<in> fset (fmdom m). the (fmlookup (fmmap ty_length (fmupd x A m)) y))
      = (\<Sum>y \<in> fset (fmdom m). the (fmlookup (fmmap ty_length m) y))"
    using x by (intro sum.cong) auto
  finally show ?thesis using Env by simp
qed

lemma env_length_env_of:
  "distinct (map fst bs) \<Longrightarrow> env_length (env_of bs \<rho>) = (\<Sum>(x, A) \<leftarrow> bs. ty_length A) + 2"
proof (induction bs \<rho> rule: env_of.induct)
  case (1 \<rho>)
  then show ?case by simp
next
  case (2 x A bs \<rho>)
  then have "x |\<notin>| edom (env_of bs \<rho>)" by (simp add: notin_edom_env_of)
  then show ?case using 2 by (simp add: env_length_ext)
qed

end
