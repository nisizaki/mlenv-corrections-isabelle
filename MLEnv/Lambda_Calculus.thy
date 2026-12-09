theory Lambda_Calculus
  imports Main
begin

section \<open>The \<open>\<lambda>\<close>-calculus of the translation semantics (Section 2.3)\<close>

text \<open>
  The translation semantics of Section 2.3 maps \<open>\<lambda>\<^sub>e\<^sub>n\<^sub>v\<close>-terms to terms of the pure
  \<open>\<lambda>\<close>-calculus with \<open>\<beta>\<close>-reduction.  This theory formalizes that calculus with de Bruijn
  indices (decision 5 of \<^verbatim>\<open>PLAN.md\<close>).  The definitions and the basic lemmas follow the
  theory \<^verbatim>\<open>HOL/Proofs/Lambda/Lambda.thy\<close> of the Isabelle distribution (by T. Nipkow),
  which is not imported.  Unlike \<open>\<lambda>\<^sub>e\<^sub>n\<^sub>v\<close>, the \<open>\<lambda>\<close>-calculus has \<open>\<alpha>\<close>-conversion
  (note G6); with de Bruijn indices, \<open>\<alpha>\<close>-equivalent \<open>\<lambda>\<close>-terms are equal.

  Names and notation differ from the paper and from that theory where they would clash:
  \<^item> the constructors are \<open>LVar\<close>, \<open>LApp\<close> (written \<open>\<degree>\<close>) and \<open>LAbs\<close>: \<open>Var\<close> and \<open>App\<close> are
    constructors of the \<open>\<lambda>\<^sub>e\<^sub>n\<^sub>v\<close>-terms, and \<open>Abs\<close> is renamed to \<open>LAbs\<close> for uniformity;
  \<^item> substitution is written \<open>t\<llangle>s/k\<rrangle>\<close>, since \<open>t[s/k]\<close> would be ambiguous with lists and
    division, and the braces \<open>\<lbrace> \<rbrace>\<close> are used by the base session for environment types;
  \<^item> the \<open>\<beta>\<close>-reduction \<open>\<rightarrow>\<^sub>\<beta>\<close> of the paper is written \<open>\<leadsto>\<^sub>\<beta>\<close>, since \<open>\<rightarrow>\<^sub>\<beta>\<close> is a reduction of
    \<open>\<lambda>\<^sub>e\<^sub>n\<^sub>v\<close> in the base session; the \<open>\<beta>\<close>-equality is \<open>=\<^sub>\<beta>\<close>, as in the paper.

  The second part of the theory defines the Church numerals and the \<open>\<lambda>\<close>-terms true, false,
  if and equal, and proves the equations of note G7 for them.  They show that the
  assumptions under which Section 2.3 is formalized (theory \<open>Semantics\<close>) can be met.
\<close>

subsection \<open>\<open>\<lambda>\<close>-terms, lifting and substitution\<close>

datatype (plugins del: "quickcheck") dB =
    LVar nat
  | LApp dB dB (infixl "\<degree>" 200)
  | LAbs dB

primrec dlift :: "dB \<Rightarrow> nat \<Rightarrow> dB" where
    "dlift (LVar i) k = (if i < k then LVar i else LVar (i + 1))"
  | "dlift (s \<degree> t) k = dlift s k \<degree> dlift t k"
  | "dlift (LAbs s) k = LAbs (dlift s (k + 1))"

primrec dsubst :: "dB \<Rightarrow> dB \<Rightarrow> nat \<Rightarrow> dB"  ("_\<llangle>_'/_\<rrangle>" [300, 0, 0] 300) where
    dsubst_LVar: "(LVar i)\<llangle>s/k\<rrangle> = (if k < i then LVar (i - 1) else if i = k then s else LVar i)"
  | dsubst_LApp: "(t \<degree> u)\<llangle>s/k\<rrangle> = t\<llangle>s/k\<rrangle> \<degree> u\<llangle>s/k\<rrangle>"
  | dsubst_LAbs: "(LAbs t)\<llangle>s/k\<rrangle> = LAbs (t\<llangle>dlift s 0/k + 1\<rrangle>)"

declare dsubst_LVar [simp del]

lemma dsubst_eq [simp]: "(LVar k)\<llangle>u/k\<rrangle> = u"
  by (simp add: dsubst_LVar)

lemma dsubst_gt [simp]: "i < j \<Longrightarrow> (LVar j)\<llangle>u/i\<rrangle> = LVar (j - 1)"
  by (simp add: dsubst_LVar)

lemma dsubst_lt [simp]: "j < i \<Longrightarrow> (LVar j)\<llangle>u/i\<rrangle> = LVar j"
  by (simp add: dsubst_LVar)

lemma dlift_dlift: "i < k + 1 \<Longrightarrow> dlift (dlift t i) (Suc k) = dlift (dlift t k) i"
  by (induct t arbitrary: i k) auto

lemma dlift_dsubst [simp]:
  "j < i + 1 \<Longrightarrow> dlift (t\<llangle>s/j\<rrangle>) i = (dlift t (i + 1))\<llangle>dlift s i/j\<rrangle>"
  by (induct t arbitrary: i j s)
    (simp_all add: diff_Suc dsubst_LVar dlift_dlift not_less_eq split: nat.split)

lemma dlift_dsubst_lt: "i < j + 1 \<Longrightarrow> dlift (t\<llangle>s/j\<rrangle>) i = (dlift t i)\<llangle>dlift s i/j + 1\<rrangle>"
proof (induct t arbitrary: i j s)
  case (LVar x)
  then show ?case by (auto simp: dsubst_LVar)
next
  case (LApp t1 t2)
  then show ?case by simp
next
  case (LAbs t)
  then show ?case by (simp add: dlift_dlift)
qed

lemma dsubst_dlift [simp]: "(dlift t k)\<llangle>s/k\<rrangle> = t"
  by (induct t arbitrary: k s) simp_all

text \<open>Lifting by several levels at once.  A term that is substituted under \<open>n\<close> binders is
  lifted \<open>n\<close> times; \<open>liftn n t k\<close> keeps such a term in one piece, and \<open>dsubst_liftn\<close>
  computes a substitution into it.  These lemmas are used, locally, in calculations with
  terms that have several abstractions (\<open>dlift_eq_liftn\<close> is not a simplification rule).\<close>

primrec liftn :: "nat \<Rightarrow> dB \<Rightarrow> nat \<Rightarrow> dB" where
    "liftn n (LVar i) k = (if i < k then LVar i else LVar (i + n))"
  | "liftn n (s \<degree> t) k = liftn n s k \<degree> liftn n t k"
  | "liftn n (LAbs s) k = LAbs (liftn n s (k + 1))"

lemma liftn_0 [simp]: "liftn 0 t k = t"
  by (induct t arbitrary: k) simp_all

lemma dlift_eq_liftn: "dlift t k = liftn 1 t k"
  by (induct t arbitrary: k) simp_all

lemma liftn_liftn: "liftn m (liftn n t k) k = liftn (m + n) t k"
  by (induct t arbitrary: k) simp_all

lemma dsubst_liftn: "k \<le> j \<Longrightarrow> j < k + n \<Longrightarrow> (liftn n t k)\<llangle>s/j\<rrangle> = liftn (n - 1) t k"
  by (induct t arbitrary: k j s) (auto simp: dsubst_LVar)

lemmas liftn_calc = dlift_eq_liftn liftn_liftn dsubst_liftn

subsection \<open>Closed \<open>\<lambda>\<close>-terms\<close>

text \<open>\<open>dclosed_at n t\<close>: every free index of \<open>t\<close> is below \<open>n\<close>.  (The name \<open>closed\<close> is a
  constant of topology in the theories that the base session imports.)\<close>

primrec dclosed_at :: "nat \<Rightarrow> dB \<Rightarrow> bool" where
    "dclosed_at n (LVar i) \<longleftrightarrow> i < n"
  | "dclosed_at n (s \<degree> t) \<longleftrightarrow> dclosed_at n s \<and> dclosed_at n t"
  | "dclosed_at n (LAbs t) \<longleftrightarrow> dclosed_at (Suc n) t"

abbreviation dclosed :: "dB \<Rightarrow> bool" where
  "dclosed t \<equiv> dclosed_at 0 t"

lemma dclosed_at_mono: "dclosed_at m t \<Longrightarrow> m \<le> n \<Longrightarrow> dclosed_at n t"
  by (induct t arbitrary: m n) auto

lemma dclosed_at_dclosed [simp]: "dclosed t \<Longrightarrow> dclosed_at n t"
  by (erule dclosed_at_mono) simp

lemma dlift_dclosed_at: "dclosed_at n t \<Longrightarrow> n \<le> k \<Longrightarrow> dlift t k = t"
  by (induct t arbitrary: n k) auto

lemma liftn_dclosed_at: "dclosed_at n t \<Longrightarrow> n \<le> k \<Longrightarrow> liftn m t k = t"
  by (induct t arbitrary: n k) auto

lemma dsubst_dclosed_at: "dclosed_at n t \<Longrightarrow> n \<le> k \<Longrightarrow> t\<llangle>s/k\<rrangle> = t"
  by (induct t arbitrary: n k s) auto

lemma dlift_dclosed [simp]: "dclosed t \<Longrightarrow> dlift t k = t"
  using dlift_dclosed_at by blast

lemma liftn_dclosed [simp]: "dclosed t \<Longrightarrow> liftn m t k = t"
  using liftn_dclosed_at by blast

lemma dsubst_dclosed [simp]: "dclosed t \<Longrightarrow> t\<llangle>s/k\<rrangle> = t"
  using dsubst_dclosed_at by blast

subsection \<open>\<open>\<beta>\<close>-reduction and \<open>\<beta>\<close>-equality\<close>

inductive lbeta :: "dB \<Rightarrow> dB \<Rightarrow> bool"  (infixl "\<leadsto>\<^sub>\<beta>" 50) where
    beta: "LAbs s \<degree> t \<leadsto>\<^sub>\<beta> s\<llangle>t/0\<rrangle>"
  | appL: "s \<leadsto>\<^sub>\<beta> t \<Longrightarrow> s \<degree> u \<leadsto>\<^sub>\<beta> t \<degree> u"
  | appR: "s \<leadsto>\<^sub>\<beta> t \<Longrightarrow> u \<degree> s \<leadsto>\<^sub>\<beta> u \<degree> t"
  | abs: "s \<leadsto>\<^sub>\<beta> t \<Longrightarrow> LAbs s \<leadsto>\<^sub>\<beta> LAbs t"

abbreviation lbeta_reds :: "dB \<Rightarrow> dB \<Rightarrow> bool"  (infixl "\<leadsto>\<^sub>\<beta>\<^sup>*" 50) where
  "s \<leadsto>\<^sub>\<beta>\<^sup>* t \<equiv> lbeta\<^sup>*\<^sup>* s t"

text \<open>The \<open>\<beta>\<close>-equality \<open>=\<^sub>\<beta>\<close> is the equivalence closure of \<open>\<leadsto>\<^sub>\<beta>\<close>.\<close>

abbreviation lbeta_eq :: "dB \<Rightarrow> dB \<Rightarrow> bool"  (infixl "=\<^sub>\<beta>" 50) where
  "s =\<^sub>\<beta> t \<equiv> equivclp lbeta s t"

lemma lbeta_beta': "t = s\<llangle>u/0\<rrangle> \<Longrightarrow> LAbs s \<degree> u \<leadsto>\<^sub>\<beta> t"
  by (simp add: lbeta.beta)

text \<open>For calculations with \<open>also\<close>: two single steps.  (The combinations with \<open>\<leadsto>\<^sub>\<beta>\<^sup>*\<close>
  are transitivity rules of \<open>Main\<close>.)\<close>

lemma lbeta_step_step [trans]: "a \<leadsto>\<^sub>\<beta> b \<Longrightarrow> b \<leadsto>\<^sub>\<beta> c \<Longrightarrow> a \<leadsto>\<^sub>\<beta>\<^sup>* c"
  by (rule converse_rtranclp_into_rtranclp[OF _ r_into_rtranclp])

lemma lbeta_reds_LAbs: "s \<leadsto>\<^sub>\<beta>\<^sup>* s' \<Longrightarrow> LAbs s \<leadsto>\<^sub>\<beta>\<^sup>* LAbs s'"
  by (induct rule: rtranclp_induct) (auto intro: rtranclp.rtrancl_into_rtrancl lbeta.abs)

lemma lbeta_reds_LAppL: "s \<leadsto>\<^sub>\<beta>\<^sup>* s' \<Longrightarrow> s \<degree> t \<leadsto>\<^sub>\<beta>\<^sup>* s' \<degree> t"
  by (induct rule: rtranclp_induct) (auto intro: rtranclp.rtrancl_into_rtrancl lbeta.appL)

lemma lbeta_reds_LAppR: "t \<leadsto>\<^sub>\<beta>\<^sup>* t' \<Longrightarrow> s \<degree> t \<leadsto>\<^sub>\<beta>\<^sup>* s \<degree> t'"
  by (induct rule: rtranclp_induct) (auto intro: rtranclp.rtrancl_into_rtrancl lbeta.appR)

lemma lbeta_reds_LApp: "s \<leadsto>\<^sub>\<beta>\<^sup>* s' \<Longrightarrow> t \<leadsto>\<^sub>\<beta>\<^sup>* t' \<Longrightarrow> s \<degree> t \<leadsto>\<^sub>\<beta>\<^sup>* s' \<degree> t'"
  by (blast intro: lbeta_reds_LAppL lbeta_reds_LAppR rtranclp_trans)

lemma dlift_preserves_lbeta: "r \<leadsto>\<^sub>\<beta> s \<Longrightarrow> dlift r i \<leadsto>\<^sub>\<beta> dlift s i"
  by (induct arbitrary: i rule: lbeta.induct) (auto intro: lbeta.intros lbeta_beta')

text \<open>A function that maps each \<open>\<beta>\<close>-step to a sequence of \<open>\<beta>\<close>-steps preserves
  \<open>\<beta>\<close>-equality.\<close>

lemma lbeta_eq_map:
  assumes step: "\<And>s t. s \<leadsto>\<^sub>\<beta> t \<Longrightarrow> f s \<leadsto>\<^sub>\<beta>\<^sup>* f t" and st: "s =\<^sub>\<beta> t"
  shows "f s =\<^sub>\<beta> f t"
  using st
proof (induct rule: equivclp_induct)
  case base
  show ?case by simp
next
  case (step y z)
  from step(2) have "f y =\<^sub>\<beta> f z"
    by (auto dest: assms(1) intro: rtranclp_into_equivclp converse_rtranclp_into_equivclp)
  with step(3) show ?case by (rule equivclp_trans)
qed

lemma lbeta_eq_LAbs: "s =\<^sub>\<beta> s' \<Longrightarrow> LAbs s =\<^sub>\<beta> LAbs s'"
  by (rule lbeta_eq_map[where f = LAbs]) (auto intro: lbeta.abs)

lemma lbeta_eq_LAppL: "s =\<^sub>\<beta> s' \<Longrightarrow> s \<degree> t =\<^sub>\<beta> s' \<degree> t"
  by (rule lbeta_eq_map[where f = "\<lambda>s. s \<degree> t"]) (auto intro: lbeta.appL)

lemma lbeta_eq_LAppR: "t =\<^sub>\<beta> t' \<Longrightarrow> s \<degree> t =\<^sub>\<beta> s \<degree> t'"
  by (rule lbeta_eq_map[where f = "\<lambda>t. s \<degree> t"]) (auto intro: lbeta.appR)

lemma lbeta_eq_LApp: "s =\<^sub>\<beta> s' \<Longrightarrow> t =\<^sub>\<beta> t' \<Longrightarrow> s \<degree> t =\<^sub>\<beta> s' \<degree> t'"
  by (blast intro: lbeta_eq_LAppL lbeta_eq_LAppR equivclp_trans)

lemma lbeta_eq_dlift: "s =\<^sub>\<beta> s' \<Longrightarrow> dlift s i =\<^sub>\<beta> dlift s' i"
  by (rule lbeta_eq_map[where f = "\<lambda>s. dlift s i"]) (auto intro: dlift_preserves_lbeta)

lemma lbeta_reds_eq: "s \<leadsto>\<^sub>\<beta>\<^sup>* t \<Longrightarrow> s =\<^sub>\<beta> t"
  by (rule rtranclp_into_equivclp)

subsection \<open>Truth values and the conditional\<close>

definition ctrue :: dB where
  "ctrue = LAbs (LAbs (LVar 1))"

definition cfalse :: dB where
  "cfalse = LAbs (LAbs (LVar 0))"

definition cif :: dB where
  "cif = LAbs (LAbs (LAbs (LVar 2 \<degree> LVar 1 \<degree> LVar 0)))"

lemma dclosed_ctrue [simp]: "dclosed ctrue"
  and dclosed_cfalse [simp]: "dclosed cfalse"
  and dclosed_cif [simp]: "dclosed cif"
  by (simp_all add: ctrue_def cfalse_def cif_def)

lemma ctrue_app: "ctrue \<degree> P \<degree> Q \<leadsto>\<^sub>\<beta>\<^sup>* P"
proof -
  have "ctrue \<degree> P \<degree> Q \<leadsto>\<^sub>\<beta> LAbs (dlift P 0) \<degree> Q"
    unfolding ctrue_def by (intro lbeta.appL lbeta_beta') (simp add: dsubst_LVar)
  also have "LAbs (dlift P 0) \<degree> Q \<leadsto>\<^sub>\<beta> P"
    by (rule lbeta_beta') (simp add: dsubst_LVar)
  finally show ?thesis by simp
qed

lemma cfalse_app: "cfalse \<degree> P \<degree> Q \<leadsto>\<^sub>\<beta>\<^sup>* Q"
proof -
  have "cfalse \<degree> P \<degree> Q \<leadsto>\<^sub>\<beta> LAbs (LVar 0) \<degree> Q"
    unfolding cfalse_def by (intro lbeta.appL lbeta_beta') (simp add: dsubst_LVar)
  also have "LAbs (LVar 0) \<degree> Q \<leadsto>\<^sub>\<beta> Q"
    by (rule lbeta_beta') (simp add: dsubst_LVar)
  finally show ?thesis by simp
qed

lemma cif_app: "cif \<degree> B \<degree> P \<degree> Q \<leadsto>\<^sub>\<beta>\<^sup>* B \<degree> P \<degree> Q"
proof -
  have "cif \<degree> B \<degree> P \<degree> Q \<leadsto>\<^sub>\<beta> LAbs (LAbs (liftn 2 B 0 \<degree> LVar 1 \<degree> LVar 0)) \<degree> P \<degree> Q"
    unfolding cif_def
    by (intro lbeta.appL lbeta_beta') (simp add: liftn_calc dsubst_LVar numeral_2_eq_2)
  also have "\<dots> \<leadsto>\<^sub>\<beta> LAbs (liftn 1 B 0 \<degree> liftn 1 P 0 \<degree> LVar 0) \<degree> Q"
    by (intro lbeta.appL lbeta_beta') (simp add: liftn_calc dsubst_LVar)
  also have "\<dots> \<leadsto>\<^sub>\<beta> B \<degree> P \<degree> Q"
    by (rule lbeta_beta') (simp add: liftn_calc dsubst_LVar)
  finally show ?thesis by simp
qed

lemma cif_ctrue: "cif \<degree> ctrue \<degree> P \<degree> Q =\<^sub>\<beta> P"
  using cif_app ctrue_app by (blast intro: lbeta_reds_eq rtranclp_trans)

lemma cif_cfalse: "cif \<degree> cfalse \<degree> P \<degree> Q =\<^sub>\<beta> Q"
  using cif_app cfalse_app by (blast intro: lbeta_reds_eq rtranclp_trans)

subsection \<open>Church numerals\<close>

text \<open>\<open>napp n f x\<close> is \<open>f\<^sup>n x\<close>, and the Church numeral of \<open>n\<close> is \<open>\<lambda>f x. f\<^sup>n x\<close>.\<close>

primrec napp :: "nat \<Rightarrow> dB \<Rightarrow> dB \<Rightarrow> dB" where
    "napp 0 f x = x"
  | "napp (Suc n) f x = f \<degree> napp n f x"

lemma dlift_napp [simp]: "dlift (napp n f x) k = napp n (dlift f k) (dlift x k)"
  by (induct n) simp_all

lemma liftn_napp [simp]: "liftn m (napp n f x) k = napp n (liftn m f k) (liftn m x k)"
  by (induct n) simp_all

lemma dsubst_napp [simp]: "(napp n f x)\<llangle>s/k\<rrangle> = napp n (f\<llangle>s/k\<rrangle>) (x\<llangle>s/k\<rrangle>)"
  by (induct n) simp_all

lemma dclosed_at_napp: "dclosed_at m f \<Longrightarrow> dclosed_at m x \<Longrightarrow> dclosed_at m (napp n f x)"
  by (induct n) simp_all

definition church :: "nat \<Rightarrow> dB" where
  "church n = LAbs (LAbs (napp n (LVar 1) (LVar 0)))"

lemma dclosed_church [simp]: "dclosed (church n)"
  by (simp add: church_def dclosed_at_napp)

lemma church_app: "church n \<degree> F \<degree> X \<leadsto>\<^sub>\<beta>\<^sup>* napp n F X"
proof -
  have "church n \<degree> F \<degree> X \<leadsto>\<^sub>\<beta> LAbs (napp n (dlift F 0) (LVar 0)) \<degree> X"
    unfolding church_def by (intro lbeta.appL lbeta_beta') (simp add: dsubst_LVar)
  also have "\<dots> \<leadsto>\<^sub>\<beta> napp n F X"
    by (rule lbeta_beta') (simp add: dsubst_LVar)
  finally show ?thesis by simp
qed

lemma lbeta_reds_napp: "x \<leadsto>\<^sub>\<beta>\<^sup>* x' \<Longrightarrow> napp n f x \<leadsto>\<^sub>\<beta>\<^sup>* napp n f x'"
  by (induct n) (simp_all add: lbeta_reds_LAppR)

text \<open>The coding of the variables by Church numerals is one-to-one (Section 2.3).\<close>

lemma napp_LVar_inject: "napp m (LVar 1) (LVar 0) = napp n (LVar 1) (LVar 0) \<Longrightarrow> m = n"
proof (induct m arbitrary: n)
  case 0
  then show ?case by (cases n) simp_all
next
  case (Suc m)
  then show ?case by (cases n) simp_all
qed

lemma inj_church: "inj church"
  by (rule injI) (simp add: church_def napp_LVar_inject)

subsection \<open>The predecessor\<close>

text \<open>\<open>pred = \<lambda>n f x. n (\<lambda>g h. h (g f)) (\<lambda>u. x) (\<lambda>u. u)\<close>.  Under the binders \<open>f\<close> and
  \<open>x\<close>, the term \<open>\<lambda>g h. h (g f)\<close> is \<open>pred_step\<close>, and \<open>\<lambda>u. x\<close> is \<open>pred_start\<close>.\<close>

definition pred_step :: dB where
  "pred_step = LAbs (LAbs (LVar 0 \<degree> (LVar 1 \<degree> LVar 3)))"

definition pred_start :: dB where
  "pred_start = LAbs (LVar 1)"

definition cid :: dB where
  "cid = LAbs (LVar 0)"

definition cpred :: dB where
  "cpred = LAbs (LAbs (LAbs (LVar 2 \<degree> pred_step \<degree> pred_start \<degree> cid)))"

lemma dclosed_cid [simp]: "dclosed cid"
  by (simp add: cid_def)

lemma dclosed_cpred [simp]: "dclosed cpred"
  by (simp add: cpred_def pred_step_def pred_start_def cid_def)

text \<open>After \<open>m + 1\<close> applications of \<open>pred_step\<close> to \<open>pred_start\<close>, the result is \<open>\<lambda>h. h (f\<^sup>m x)\<close>
  (under the binders \<open>f\<close> and \<open>x\<close>, and \<open>h\<close>: \<open>f\<close> is index 2 and \<open>x\<close> is index 1).\<close>

lemma pred_iter: "napp (Suc m) pred_step pred_start \<leadsto>\<^sub>\<beta>\<^sup>* LAbs (LVar 0 \<degree> napp m (LVar 2) (LVar 1))"
proof (induct m)
  case 0
  have "pred_step \<degree> pred_start \<leadsto>\<^sub>\<beta> LAbs (LVar 0 \<degree> (LAbs (LVar 2) \<degree> LVar 2))"
    unfolding pred_step_def pred_start_def by (rule lbeta_beta') (simp add: dsubst_LVar)
  also have "\<dots> \<leadsto>\<^sub>\<beta> LAbs (LVar 0 \<degree> LVar 1)"
    by (intro lbeta.abs lbeta.appR lbeta_beta') (simp add: dsubst_LVar)
  finally show ?case by simp
next
  case (Suc m)
  let ?N = "napp m (LVar 2) (LVar 1)"
  have "napp (Suc (Suc m)) pred_step pred_start = pred_step \<degree> napp (Suc m) pred_step pred_start"
    by simp
  also have "\<dots> \<leadsto>\<^sub>\<beta>\<^sup>* pred_step \<degree> LAbs (LVar 0 \<degree> ?N)"
    using Suc by (rule lbeta_reds_LAppR)
  also have "pred_step \<degree> LAbs (LVar 0 \<degree> ?N) \<leadsto>\<^sub>\<beta> LAbs (LVar 0 \<degree> (LAbs (LVar 0 \<degree> dlift ?N 1) \<degree> LVar 2))"
    unfolding pred_step_def by (rule lbeta_beta') (simp add: dsubst_LVar)
  also have "\<dots> \<leadsto>\<^sub>\<beta> LAbs (LVar 0 \<degree> (LVar 2 \<degree> ?N))"
    by (intro lbeta.abs lbeta.appR lbeta_beta') (simp add: dsubst_LVar)
  finally show ?case by simp
qed

lemma pred_iter_cid: "napp m pred_step pred_start \<degree> cid \<leadsto>\<^sub>\<beta>\<^sup>* napp (m - 1) (LVar 1) (LVar 0)"
proof (cases m)
  case 0
  have "pred_start \<degree> cid \<leadsto>\<^sub>\<beta> LVar 0"
    unfolding pred_start_def by (rule lbeta_beta') (simp add: dsubst_LVar)
  then show ?thesis using 0 by simp
next
  case (Suc k)
  have "napp m pred_step pred_start \<degree> cid \<leadsto>\<^sub>\<beta>\<^sup>* LAbs (LVar 0 \<degree> napp k (LVar 2) (LVar 1)) \<degree> cid"
    using Suc pred_iter by (simp add: lbeta_reds_LAppL)
  also have "\<dots> \<leadsto>\<^sub>\<beta> cid \<degree> napp k (LVar 1) (LVar 0)"
    unfolding cid_def by (rule lbeta_beta') (simp add: dsubst_LVar)
  also have "\<dots> \<leadsto>\<^sub>\<beta> napp k (LVar 1) (LVar 0)"
    unfolding cid_def by (rule lbeta_beta') (simp add: dsubst_LVar)
  finally show ?thesis using Suc by simp
qed

theorem cpred_church: "cpred \<degree> church m \<leadsto>\<^sub>\<beta>\<^sup>* church (m - 1)"
proof -
  have "cpred \<degree> church m \<leadsto>\<^sub>\<beta> LAbs (LAbs (church m \<degree> pred_step \<degree> pred_start \<degree> cid))"
    unfolding cpred_def
    by (rule lbeta_beta') (simp add: pred_step_def pred_start_def cid_def dsubst_LVar)
  also have "\<dots> \<leadsto>\<^sub>\<beta>\<^sup>* LAbs (LAbs (napp m pred_step pred_start \<degree> cid))"
    by (intro lbeta_reds_LAbs lbeta_reds_LAppL church_app)
  also have "\<dots> \<leadsto>\<^sub>\<beta>\<^sup>* LAbs (LAbs (napp (m - 1) (LVar 1) (LVar 0)))"
    by (intro lbeta_reds_LAbs pred_iter_cid)
  finally show ?thesis by (simp add: church_def)
qed

subsection \<open>Subtraction, the test for zero, conjunction and equality\<close>

definition csub :: dB where
  "csub = LAbs (LAbs (LVar 0 \<degree> cpred \<degree> LVar 1))"

definition ciszero :: dB where
  "ciszero = LAbs (LVar 0 \<degree> LAbs cfalse \<degree> ctrue)"

definition cand :: dB where
  "cand = LAbs (LAbs (LVar 1 \<degree> LVar 0 \<degree> cfalse))"

definition cequal :: dB where
  "cequal = LAbs (LAbs (cand \<degree> (ciszero \<degree> (csub \<degree> LVar 1 \<degree> LVar 0))
                               \<degree> (ciszero \<degree> (csub \<degree> LVar 0 \<degree> LVar 1))))"

lemma dclosed_csub [simp]: "dclosed csub"
  and dclosed_ciszero [simp]: "dclosed ciszero"
  and dclosed_cand [simp]: "dclosed cand"
  and dclosed_cequal [simp]: "dclosed cequal"
  by (simp_all add: csub_def ciszero_def cand_def cequal_def)

lemma napp_cpred: "napp n cpred (church m) \<leadsto>\<^sub>\<beta>\<^sup>* church (m - n)"
proof (induct n)
  case 0
  show ?case by simp
next
  case (Suc n)
  have "napp (Suc n) cpred (church m) \<leadsto>\<^sub>\<beta>\<^sup>* cpred \<degree> church (m - n)"
    using Suc by (simp add: lbeta_reds_LAppR)
  also have "\<dots> \<leadsto>\<^sub>\<beta>\<^sup>* church (m - Suc n)"
  proof -
    have eq: "m - n - 1 = m - Suc n"
      by simp
    show ?thesis
      using cpred_church[of "m - n"] unfolding eq .
  qed
  finally show ?case .
qed

theorem csub_church: "csub \<degree> church m \<degree> church n \<leadsto>\<^sub>\<beta>\<^sup>* church (m - n)"
proof -
  have "csub \<degree> church m \<degree> church n \<leadsto>\<^sub>\<beta> LAbs (LVar 0 \<degree> cpred \<degree> church m) \<degree> church n"
    unfolding csub_def by (intro lbeta.appL lbeta_beta') (simp add: dsubst_LVar)
  also have "\<dots> \<leadsto>\<^sub>\<beta> church n \<degree> cpred \<degree> church m"
    by (rule lbeta_beta') (simp add: dsubst_LVar)
  also have "\<dots> \<leadsto>\<^sub>\<beta>\<^sup>* napp n cpred (church m)"
    by (rule church_app)
  also have "\<dots> \<leadsto>\<^sub>\<beta>\<^sup>* church (m - n)"
    by (rule napp_cpred)
  finally show ?thesis .
qed

theorem ciszero_church: "ciszero \<degree> church n \<leadsto>\<^sub>\<beta>\<^sup>* (if n = 0 then ctrue else cfalse)"
proof -
  have "ciszero \<degree> church n \<leadsto>\<^sub>\<beta> church n \<degree> LAbs cfalse \<degree> ctrue"
    unfolding ciszero_def by (rule lbeta_beta') (simp add: dsubst_LVar)
  also have "\<dots> \<leadsto>\<^sub>\<beta>\<^sup>* napp n (LAbs cfalse) ctrue"
    by (rule church_app)
  also have "\<dots> \<leadsto>\<^sub>\<beta>\<^sup>* (if n = 0 then ctrue else cfalse)"
  proof (cases n)
    case 0
    then show ?thesis by simp
  next
    case (Suc k)
    have "LAbs cfalse \<degree> napp k (LAbs cfalse) ctrue \<leadsto>\<^sub>\<beta> cfalse"
      by (rule lbeta_beta') (simp add: dsubst_LVar)
    then show ?thesis using Suc by simp
  qed
  finally show ?thesis .
qed

lemma cand_app: "cand \<degree> P \<degree> Q \<leadsto>\<^sub>\<beta>\<^sup>* P \<degree> Q \<degree> cfalse"
proof -
  have "cand \<degree> P \<degree> Q \<leadsto>\<^sub>\<beta> LAbs (dlift P 0 \<degree> LVar 0 \<degree> cfalse) \<degree> Q"
    unfolding cand_def by (intro lbeta.appL lbeta_beta') (simp add: dsubst_LVar)
  also have "\<dots> \<leadsto>\<^sub>\<beta> P \<degree> Q \<degree> cfalse"
    by (rule lbeta_beta') (simp add: dsubst_LVar)
  finally show ?thesis by simp
qed

lemma cequal_app:
  "cequal \<degree> M \<degree> N \<leadsto>\<^sub>\<beta>\<^sup>* cand \<degree> (ciszero \<degree> (csub \<degree> M \<degree> N)) \<degree> (ciszero \<degree> (csub \<degree> N \<degree> M))"
proof -
  have "cequal \<degree> M \<degree> N \<leadsto>\<^sub>\<beta>
      LAbs (cand \<degree> (ciszero \<degree> (csub \<degree> dlift M 0 \<degree> LVar 0)) \<degree> (ciszero \<degree> (csub \<degree> LVar 0 \<degree> dlift M 0)))
      \<degree> N"
    unfolding cequal_def by (intro lbeta.appL lbeta_beta') (simp add: dsubst_LVar)
  also have "\<dots> \<leadsto>\<^sub>\<beta> cand \<degree> (ciszero \<degree> (csub \<degree> M \<degree> N)) \<degree> (ciszero \<degree> (csub \<degree> N \<degree> M))"
    by (rule lbeta_beta') (simp add: dsubst_LVar)
  finally show ?thesis by simp
qed

lemma ciszero_csub_church:
  "ciszero \<degree> (csub \<degree> church m \<degree> church n) =\<^sub>\<beta> (if m \<le> n then ctrue else cfalse)"
proof -
  have "ciszero \<degree> (csub \<degree> church m \<degree> church n) \<leadsto>\<^sub>\<beta>\<^sup>* ciszero \<degree> church (m - n)"
    by (intro lbeta_reds_LAppR csub_church)
  also have "\<dots> \<leadsto>\<^sub>\<beta>\<^sup>* (if m - n = 0 then ctrue else cfalse)"
    by (rule ciszero_church)
  finally show ?thesis by (simp add: lbeta_reds_eq)
qed

theorem cequal_church: "cequal \<degree> church m \<degree> church n =\<^sub>\<beta> (if m = n then ctrue else cfalse)"
proof -
  let ?a = "if m \<le> n then ctrue else cfalse" and ?b = "if n \<le> m then ctrue else cfalse"
  have "cequal \<degree> church m \<degree> church n =\<^sub>\<beta>
      cand \<degree> (ciszero \<degree> (csub \<degree> church m \<degree> church n)) \<degree> (ciszero \<degree> (csub \<degree> church n \<degree> church m))"
    by (rule lbeta_reds_eq, rule cequal_app)
  also have "\<dots> =\<^sub>\<beta> cand \<degree> ?a \<degree> ?b"
    by (intro lbeta_eq_LApp equivclp_refl ciszero_csub_church)
  also have "\<dots> =\<^sub>\<beta> ?a \<degree> ?b \<degree> cfalse"
    by (rule lbeta_reds_eq, rule cand_app)
  also have "\<dots> =\<^sub>\<beta> (if m = n then ctrue else cfalse)"
  proof (cases "m \<le> n")
    case True
    then have "?a \<degree> ?b \<degree> cfalse \<leadsto>\<^sub>\<beta>\<^sup>* ?b"
      by (simp add: ctrue_app)
    then show ?thesis using True by (auto simp: lbeta_reds_eq)
  next
    case False
    then have "?a \<degree> ?b \<degree> cfalse \<leadsto>\<^sub>\<beta>\<^sup>* cfalse"
      by (simp add: cfalse_app)
    then show ?thesis using False by (auto simp: lbeta_reds_eq)
  qed
  finally show ?thesis .
qed

end
