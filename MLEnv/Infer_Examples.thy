theory Infer_Examples
  imports Infer
begin

section \<open>The examples of Section 5.2\<close>

text \<open>
  The examples of \<^verbatim>\<open>md/5-2-revised.md\<close> (note G34): the typings that example (i) derives, the
  quantified set of its call (1.2), and the results of infer on both terms.  The last two
  subsections formalize the claim of note G21 (\<^verbatim>\<open>md/4-1-revised.md\<close>) that the algorithm with
  the printed closure succeeds on the term of its counterexample, and a counterexample showing
  that the restriction of Theorem 9 to terms without environment composition cannot be extended
  to the let-expressions of Section 3.4.
\<close>

text \<open>Inversion of infer for the case \<open>M \<circ> N\<close>, for any result.\<close>

lemma infer_CompE_gen:
  assumes run: "infer As E (Comp M N) B V r"
  obtains \<rho> r1 where "Inr \<rho> |\<notin>| V" "pvar \<rho> = {||}"
    "infer As E N (TEnv (Env fmempty \<rho>)) (finsert (Inr \<rho>) V) r1"
    "case r1 of None \<Rightarrow> r = None | Some (\<theta>\<^sub>1, V\<^sub>1) \<Rightarrow> (\<exists>r2.
       infer (comp_qvars As E \<theta>\<^sub>1 \<rho>) (snd \<theta>\<^sub>1 \<rho>) M (tsubst \<theta>\<^sub>1 B) V\<^sub>1 r2 \<and>
       r = map_option (\<lambda>(\<theta>\<^sub>2, V\<^sub>2). (\<theta>\<^sub>1 \<circ>\<^sub>s \<theta>\<^sub>2, V\<^sub>2)) r2)"
  using run
proof (cases rule: infer.cases)
  case (Comp \<rho> \<theta>\<^sub>1 V\<^sub>1 r2)
  show ?thesis
  proof (rule that[of \<rho> "Some (\<theta>\<^sub>1, V\<^sub>1)"])
    show "Inr \<rho> |\<notin>| V" "pvar \<rho> = {||}" using Comp by simp_all
    show "infer As E N (TEnv (Env fmempty \<rho>)) (finsert (Inr \<rho>) V) (Some (\<theta>\<^sub>1, V\<^sub>1))" using Comp by simp
    have h2: "infer (comp_qvars As E \<theta>\<^sub>1 \<rho>) (snd \<theta>\<^sub>1 \<rho>) M (tsubst \<theta>\<^sub>1 B) V\<^sub>1 r2 \<and>
        r = map_option (\<lambda>(\<theta>\<^sub>2, V\<^sub>2). (\<theta>\<^sub>1 \<circ>\<^sub>s \<theta>\<^sub>2, V\<^sub>2)) r2"
      using Comp by simp
    show "case Some (\<theta>\<^sub>1, V\<^sub>1) of None \<Rightarrow> r = None | Some (\<theta>\<^sub>1, V\<^sub>1) \<Rightarrow> (\<exists>r2.
       infer (comp_qvars As E \<theta>\<^sub>1 \<rho>) (snd \<theta>\<^sub>1 \<rho>) M (tsubst \<theta>\<^sub>1 B) V\<^sub>1 r2 \<and>
       r = map_option (\<lambda>(\<theta>\<^sub>2, V\<^sub>2). (\<theta>\<^sub>1 \<circ>\<^sub>s \<theta>\<^sub>2, V\<^sub>2)) r2)"
      by (simp only: option.case prod.case, rule exI[of _ r2], rule h2)
  qed
next
  case (Comp_fail \<rho>)
  show ?thesis
  proof (rule that[of \<rho> None])
    show "Inr \<rho> |\<notin>| V" "pvar \<rho> = {||}" using Comp_fail by simp_all
    show "infer As E N (TEnv (Env fmempty \<rho>)) (finsert (Inr \<rho>) V) None" using Comp_fail by simp
    show "case None of None \<Rightarrow> r = None | Some (\<theta>\<^sub>1, V\<^sub>1) \<Rightarrow> (\<exists>r2.
       infer (comp_qvars As E \<theta>\<^sub>1 \<rho>) (snd \<theta>\<^sub>1 \<rho>) M (tsubst \<theta>\<^sub>1 B) V\<^sub>1 r2 \<and>
       r = map_option (\<lambda>(\<theta>\<^sub>2, V\<^sub>2). (\<theta>\<^sub>1 \<circ>\<^sub>s \<theta>\<^sub>2, V\<^sub>2)) r2)"
      using Comp_fail by simp
  qed
qed

lemma Abs_fset_singleton: "Abs_fset {a} = {|a|}"
proof -
  have "fset {|a|} = {a}" by simp
  then show ?thesis by (metis fset_inverse)
qed

lemma Abs_fset_empty: "Abs_fset {} = {||}"
  by (metis bot_fset.rep_eq fset_inverse)

lemma ftv_env_two:
  assumes "f \<noteq> x"
  shows "ftv_env (\<lbrace>f : A\<rbrace> \<lbrace>x : B\<rbrace> Env fmempty \<rho>) = ftv A \<union> ftv B \<union> {Inr \<rho>}"
proof -
  have x1: "f |\<notin>| edom (\<lbrace>x : B\<rbrace> Env fmempty \<rho>)" using assms by simp
  have x2: "x |\<notin>| edom (Env fmempty \<rho>)" by simp
  have "ftv_env (\<lbrace>f : A\<rbrace> \<lbrace>x : B\<rbrace> Env fmempty \<rho>) = ftv A \<union> ftv_env (\<lbrace>x : B\<rbrace> Env fmempty \<rho>)"
    by (rule ftv_env_ext[OF x1])
  also have "\<dots> = ftv A \<union> (ftv B \<union> ftv_env (Env fmempty \<rho>))" by (simp only: ftv_env_ext[OF x2])
  also have "\<dots> = ftv A \<union> ftv B \<union> {Inr \<rho>}" by simp
  finally show ?thesis .
qed

lemma ssubst_sforall_empty_var: "ssubst_env \<theta> (sforall_set {||} (Env fmempty \<rho>)) = smono_env (snd \<theta> \<rho>)"
  by (simp only: sforall_set_empty ssubst_env_smono esubst_var)

subsection \<open>Example (i)\<close>

text \<open>Example (i): the term \<open>(f f) \<circ> ((\<lambda>f.id)(\<lambda>x.x))\<close>, for distinct \<open>f\<close> and \<open>x\<close>.  The typings
  that the example derives from the results of the calls, with \<open>PVar(\<rho>\<^sub>3) = {f, x}\<close> (note G34),
  and the quantified set \<open>{\<alpha>\<^sub>5}\<close> of the call (1.2).\<close>

context
  fixes f x :: var and \<gamma>\<^sub>1 \<gamma>\<^sub>2 \<alpha>\<^sub>5 \<alpha>\<^sub>8 :: tvar and \<rho>\<^sub>3 :: evar
  assumes fx: "f \<noteq> x" and p3: "pvar \<rho>\<^sub>3 = {|f, x|}"
begin

text \<open>The typing of the subterm \<open>(\<lambda>f.id)(\<lambda>x.x)\<close>, from the result of (1.1).\<close>

lemma example_5_2_i_N:
  "smono_env (\<lbrace>f : TVar \<gamma>\<^sub>1\<rbrace> \<lbrace>x : TVar \<gamma>\<^sub>2\<rbrace> Env fmempty \<rho>\<^sub>3) \<triangleright> App (Lam f Id) (Lam x (Var x)) :
     TEnv (\<lbrace>f : TVar \<alpha>\<^sub>5 \<rightarrow> TVar \<alpha>\<^sub>5\<rbrace> \<lbrace>x : TVar \<gamma>\<^sub>2\<rbrace> Env fmempty \<rho>\<^sub>3)"
proof -
  let ?m = "fmupd x (smono (TVar \<gamma>\<^sub>2)) fmempty"
  have \<epsilon>: "smono_env (\<lbrace>f : TVar \<gamma>\<^sub>1\<rbrace> \<lbrace>x : TVar \<gamma>\<^sub>2\<rbrace> Env fmempty \<rho>\<^sub>3) = SE (fmupd f (smono (TVar \<gamma>\<^sub>1)) ?m) \<rho>\<^sub>3"
    by (simp add: fmmap_fmupd)
  have v1: "valid_senv (SE (fmupd f (smono (TVar \<alpha>\<^sub>5 \<rightarrow> TVar \<alpha>\<^sub>5)) ?m) \<rho>\<^sub>3)"
  proof -
    have "valid_env (\<lbrace>f : TVar \<alpha>\<^sub>5 \<rightarrow> TVar \<alpha>\<^sub>5\<rbrace> \<lbrace>x : TVar \<gamma>\<^sub>2\<rbrace> Env fmempty \<rho>\<^sub>3)" using p3 by simp
    then have "valid_senv (smono_env (\<lbrace>f : TVar \<alpha>\<^sub>5 \<rightarrow> TVar \<alpha>\<^sub>5\<rbrace> \<lbrace>x : TVar \<gamma>\<^sub>2\<rbrace> Env fmempty \<rho>\<^sub>3))" by simp
    then show ?thesis by (simp add: fmmap_fmupd)
  qed
  have tId: "SE (fmupd f (smono (TVar \<alpha>\<^sub>5 \<rightarrow> TVar \<alpha>\<^sub>5)) ?m) \<rho>\<^sub>3 \<triangleright> Id :
      TEnv (\<lbrace>f : TVar \<alpha>\<^sub>5 \<rightarrow> TVar \<alpha>\<^sub>5\<rbrace> \<lbrace>x : TVar \<gamma>\<^sub>2\<rbrace> Env fmempty \<rho>\<^sub>3)"
  proof -
    have "SE (fmupd f (smono (TVar \<alpha>\<^sub>5 \<rightarrow> TVar \<alpha>\<^sub>5)) ?m) \<rho>\<^sub>3 \<triangleright> Id :
        TEnv (sinst_env (\<lambda>_. TVar 0) (SE (fmupd f (smono (TVar \<alpha>\<^sub>5 \<rightarrow> TVar \<alpha>\<^sub>5)) ?m) \<rho>\<^sub>3))"
      by (rule sdtyping.Id) (use v1 in simp_all)
    then show ?thesis by (simp add: fmmap_fmupd)
  qed
  have tLf: "SE (fmupd f (smono (TVar \<gamma>\<^sub>1)) ?m) \<rho>\<^sub>3 \<triangleright> Lam f Id :
      (TVar \<alpha>\<^sub>5 \<rightarrow> TVar \<alpha>\<^sub>5) \<rightarrow> TEnv (\<lbrace>f : TVar \<alpha>\<^sub>5 \<rightarrow> TVar \<alpha>\<^sub>5\<rbrace> \<lbrace>x : TVar \<gamma>\<^sub>2\<rbrace> Env fmempty \<rho>\<^sub>3)"
    using tId by (rule sdtyping.Lam) simp
  have \<epsilon>': "SE (fmupd f (smono (TVar \<gamma>\<^sub>1)) ?m) \<rho>\<^sub>3 =
      SE (fmupd x (smono (TVar \<gamma>\<^sub>2)) (fmupd f (smono (TVar \<gamma>\<^sub>1)) fmempty)) \<rho>\<^sub>3"
    using fx by (simp add: fmupd_reorder_neq)
  have v2: "valid_senv (SE (fmupd x (smono (TVar \<alpha>\<^sub>5)) (fmupd f (smono (TVar \<gamma>\<^sub>1)) fmempty)) \<rho>\<^sub>3)"
  proof -
    have "valid_env (\<lbrace>x : TVar \<alpha>\<^sub>5\<rbrace> \<lbrace>f : TVar \<gamma>\<^sub>1\<rbrace> Env fmempty \<rho>\<^sub>3)" using p3 by simp
    then have "valid_senv (smono_env (\<lbrace>x : TVar \<alpha>\<^sub>5\<rbrace> \<lbrace>f : TVar \<gamma>\<^sub>1\<rbrace> Env fmempty \<rho>\<^sub>3))" by simp
    then show ?thesis by (simp add: fmmap_fmupd)
  qed
  have tVx: "SE (fmupd x (smono (TVar \<alpha>\<^sub>5)) (fmupd f (smono (TVar \<gamma>\<^sub>1)) fmempty)) \<rho>\<^sub>3 \<triangleright> Var x : TVar \<alpha>\<^sub>5"
  proof -
    have "SE (fmupd x (smono (TVar \<alpha>\<^sub>5)) (fmupd f (smono (TVar \<gamma>\<^sub>1)) fmempty)) \<rho>\<^sub>3 \<triangleright> Var x :
        sinst (\<lambda>_. TVar 0) (smono (TVar \<alpha>\<^sub>5))"
      by (rule sdtyping.Var) (use v2 in simp_all)
    then show ?thesis by simp
  qed
  have tLx: "SE (fmupd x (smono (TVar \<gamma>\<^sub>2)) (fmupd f (smono (TVar \<gamma>\<^sub>1)) fmempty)) \<rho>\<^sub>3 \<triangleright> Lam x (Var x) :
      TVar \<alpha>\<^sub>5 \<rightarrow> TVar \<alpha>\<^sub>5"
    using tVx by (rule sdtyping.Lam) simp
  have "SE (fmupd f (smono (TVar \<gamma>\<^sub>1)) ?m) \<rho>\<^sub>3 \<triangleright> App (Lam f Id) (Lam x (Var x)) :
      TEnv (\<lbrace>f : TVar \<alpha>\<^sub>5 \<rightarrow> TVar \<alpha>\<^sub>5\<rbrace> \<lbrace>x : TVar \<gamma>\<^sub>2\<rbrace> Env fmempty \<rho>\<^sub>3)"
    using tLf tLx[folded \<epsilon>'] by (rule sdtyping.App)
  then show ?thesis by (simp only: \<epsilon>)
qed

text \<open>The typing of the subterm \<open>f f\<close>, from the result of (1.2).\<close>

lemma example_5_2_i_ff:
  "sforall_set {|\<alpha>\<^sub>5|} (\<lbrace>f : TVar \<alpha>\<^sub>5 \<rightarrow> TVar \<alpha>\<^sub>5\<rbrace> \<lbrace>x : TVar \<gamma>\<^sub>2\<rbrace> Env fmempty \<rho>\<^sub>3) \<triangleright> App (Var f) (Var f) :
     TVar \<alpha>\<^sub>8 \<rightarrow> TVar \<alpha>\<^sub>8"
proof -
  let ?H = "\<lbrace>f : TVar \<alpha>\<^sub>5 \<rightarrow> TVar \<alpha>\<^sub>5\<rbrace> \<lbrace>x : TVar \<gamma>\<^sub>2\<rbrace> Env fmempty \<rho>\<^sub>3"
  obtain m\<^sub>0 \<rho>' where e0: "sforall_set {|\<alpha>\<^sub>5|} (\<lbrace>x : TVar \<gamma>\<^sub>2\<rbrace> Env fmempty \<rho>\<^sub>3) = SE m\<^sub>0 \<rho>'"
    by (cases "sforall_set {|\<alpha>\<^sub>5|} (\<lbrace>x : TVar \<gamma>\<^sub>2\<rbrace> Env fmempty \<rho>\<^sub>3)")
  let ?\<sigma> = "sclose_map (\<lambda>\<alpha>. if \<alpha> |\<in>| {|\<alpha>\<^sub>5|} then Some \<alpha> else None) (smono (TVar \<alpha>\<^sub>5 \<rightarrow> TVar \<alpha>\<^sub>5))"
  have eS: "sforall_set {|\<alpha>\<^sub>5|} ?H = SE (fmupd f ?\<sigma> m\<^sub>0) \<rho>'" using e0 by (rule sforall_set_ext)
  have \<sigma>: "?\<sigma> = SFun (SBnd \<alpha>\<^sub>5) (SBnd \<alpha>\<^sub>5)" by simp
  have vS: "valid_senv (SE (fmupd f ?\<sigma> m\<^sub>0) \<rho>')"
  proof -
    have "valid_senv (sforall_set {|\<alpha>\<^sub>5|} ?H)" using p3 by simp
    then show ?thesis by (simp only: eS)
  qed
  have t1: "SE (fmupd f ?\<sigma> m\<^sub>0) \<rho>' \<triangleright> Var f : sinst (\<lambda>_. TVar \<alpha>\<^sub>8 \<rightarrow> TVar \<alpha>\<^sub>8) ?\<sigma>"
    by (rule sdtyping.Var) (use vS in simp_all)
  have t2: "SE (fmupd f ?\<sigma> m\<^sub>0) \<rho>' \<triangleright> Var f : sinst (\<lambda>_. TVar \<alpha>\<^sub>8) ?\<sigma>"
    by (rule sdtyping.Var) (use vS in simp_all)
  have t1': "SE (fmupd f ?\<sigma> m\<^sub>0) \<rho>' \<triangleright> Var f : (TVar \<alpha>\<^sub>8 \<rightarrow> TVar \<alpha>\<^sub>8) \<rightarrow> (TVar \<alpha>\<^sub>8 \<rightarrow> TVar \<alpha>\<^sub>8)"
    using t1 by (simp only: \<sigma> sinst.simps)
  have t2': "SE (fmupd f ?\<sigma> m\<^sub>0) \<rho>' \<triangleright> Var f : TVar \<alpha>\<^sub>8 \<rightarrow> TVar \<alpha>\<^sub>8"
    using t2 by (simp only: \<sigma> sinst.simps)
  have "SE (fmupd f ?\<sigma> m\<^sub>0) \<rho>' \<triangleright> App (Var f) (Var f) : TVar \<alpha>\<^sub>8 \<rightarrow> TVar \<alpha>\<^sub>8"
    using t1' t2' by (rule sdtyping.App)
  then show ?thesis by (simp only: eS)
qed

text \<open>The quantified set of the call (1.2): with the result \<open>\<theta>\<close> of (1.1),
  \<open>Ftv(\<rho>\<^sub>1\<theta>) - (Ftv(\<rho>\<theta>) - {}) = {\<alpha>\<^sub>5}\<close>, where \<open>\<rho>\<^sub>1\<theta> = {f : \<alpha>\<^sub>5 \<rightarrow> \<alpha>\<^sub>5}{x : \<gamma>\<^sub>2}\<rho>\<^sub>3\<close> and
  \<open>\<rho>\<theta> = {f : \<gamma>\<^sub>1}{x : \<gamma>\<^sub>2}\<rho>\<^sub>3\<close>; \<open>\<alpha>\<^sub>5\<close> occurs in one binding (note G32).\<close>

lemma example_5_2_i_qvars:
  assumes "\<alpha>\<^sub>5 \<noteq> \<gamma>\<^sub>1" and "\<alpha>\<^sub>5 \<noteq> \<gamma>\<^sub>2"
  shows "clos_vars (\<lbrace>f : TVar \<alpha>\<^sub>5 \<rightarrow> TVar \<alpha>\<^sub>5\<rbrace> \<lbrace>x : TVar \<gamma>\<^sub>2\<rbrace> Env fmempty \<rho>\<^sub>3) {\<gamma>\<^sub>1, \<gamma>\<^sub>2} = {\<alpha>\<^sub>5}"
proof (rule set_eqI)
  fix b
  let ?H = "\<lbrace>f : TVar \<alpha>\<^sub>5 \<rightarrow> TVar \<alpha>\<^sub>5\<rbrace> \<lbrace>x : TVar \<gamma>\<^sub>2\<rbrace> Env fmempty \<rho>\<^sub>3"
  have lk: "elookup ?H z = (if f = z then Some (TVar \<alpha>\<^sub>5 \<rightarrow> TVar \<alpha>\<^sub>5) else if x = z then Some (TVar \<gamma>\<^sub>2) else None)"
    for z by simp
  show "b \<in> clos_vars ?H {\<gamma>\<^sub>1, \<gamma>\<^sub>2} \<longleftrightarrow> b \<in> {\<alpha>\<^sub>5}"
  proof
    assume "b \<in> clos_vars ?H {\<gamma>\<^sub>1, \<gamma>\<^sub>2}"
    then have mem: "b \<notin> {\<gamma>\<^sub>1, \<gamma>\<^sub>2} \<and> (\<exists>!z. \<exists>A. elookup ?H z = Some A \<and> Inl b \<in> ftv A)"
      by (simp only: clos_vars_def mem_Collect_eq simp_thms)
    then have nb: "b \<notin> {\<gamma>\<^sub>1, \<gamma>\<^sub>2}" and ex: "\<exists>!z. \<exists>A. elookup ?H z = Some A \<and> Inl b \<in> ftv A"
      by (rule conjunct1, rule conjunct2)
    from ex1_implies_ex[OF ex] obtain z A where zA: "elookup ?H z = Some A" and bA: "Inl b \<in> ftv A"
      by blast
    have "A = TVar \<alpha>\<^sub>5 \<rightarrow> TVar \<alpha>\<^sub>5 \<or> A = TVar \<gamma>\<^sub>2" using zA by (auto simp: lk split: if_splits)
    then show "b \<in> {\<alpha>\<^sub>5}" using bA nb by auto
  next
    assume "b \<in> {\<alpha>\<^sub>5}"
    then have b: "b = \<alpha>\<^sub>5" by simp
    have "\<exists>!z. \<exists>A. elookup ?H z = Some A \<and> Inl \<alpha>\<^sub>5 \<in> ftv A"
    proof (rule ex1I[of _ f])
      show "\<exists>A. elookup ?H f = Some A \<and> Inl \<alpha>\<^sub>5 \<in> ftv A" by simp
      fix z
      assume "\<exists>A. elookup ?H z = Some A \<and> Inl \<alpha>\<^sub>5 \<in> ftv A"
      then obtain A where zA: "elookup ?H z = Some A" and \<alpha>A: "Inl \<alpha>\<^sub>5 \<in> ftv A" by blast
      show "z = f"
      proof (rule ccontr)
        assume "z \<noteq> f"
        then have "f \<noteq> z" by blast
        then have "A = TVar \<gamma>\<^sub>2" using zA by (simp only: lk if_False) (auto split: if_splits)
        with \<alpha>A assms(2) show False by simp
      qed
    qed
    moreover have "\<alpha>\<^sub>5 \<notin> {\<gamma>\<^sub>1, \<gamma>\<^sub>2}" using assms by simp
    ultimately have "\<alpha>\<^sub>5 \<in> clos_vars ?H {\<gamma>\<^sub>1, \<gamma>\<^sub>2}"
      unfolding clos_vars_def mem_Collect_eq by (intro conjI)
    then show "b \<in> clos_vars ?H {\<gamma>\<^sub>1, \<gamma>\<^sub>2}" by (simp only: b)
  qed
qed

text \<open>The typing of the whole term that the example derives from the result of (1).\<close>

lemma example_5_2_i_typing:
  assumes "\<alpha>\<^sub>5 \<noteq> \<gamma>\<^sub>1" and "\<alpha>\<^sub>5 \<noteq> \<gamma>\<^sub>2"
  shows "smono_env (\<lbrace>f : TVar \<gamma>\<^sub>1\<rbrace> \<lbrace>x : TVar \<gamma>\<^sub>2\<rbrace> Env fmempty \<rho>\<^sub>3) \<triangleright>
    Comp (App (Var f) (Var f)) (App (Lam f Id) (Lam x (Var x))) : TVar \<alpha>\<^sub>8 \<rightarrow> TVar \<alpha>\<^sub>8"
proof -
  let ?E = "\<lbrace>f : TVar \<gamma>\<^sub>1\<rbrace> \<lbrace>x : TVar \<gamma>\<^sub>2\<rbrace> Env fmempty \<rho>\<^sub>3"
  let ?H = "\<lbrace>f : TVar \<alpha>\<^sub>5 \<rightarrow> TVar \<alpha>\<^sub>5\<rbrace> \<lbrace>x : TVar \<gamma>\<^sub>2\<rbrace> Env fmempty \<rho>\<^sub>3"
  have F: "Ftv_env (smono_env ?E) = {\<gamma>\<^sub>1, \<gamma>\<^sub>2}"
    unfolding Ftv_env_smono ftv_env_two[OF fx] by auto
  have cv: "clos_vars ?H (Ftv_env (smono_env ?E)) = {\<alpha>\<^sub>5}"
    unfolding F using assms by (rule example_5_2_i_qvars)
  have cl: "closure ?H (Ftv_env (smono_env ?E)) = sforall_set {|\<alpha>\<^sub>5|} ?H"
    unfolding closure_sforall_set cv Abs_fset_singleton ..
  show ?thesis
  proof (rule sdtyping.Comp)
    show "smono_env ?E \<triangleright> App (Lam f Id) (Lam x (Var x)) : TEnv ?H" by (rule example_5_2_i_N)
    show "closure ?H (Ftv_env (smono_env ?E)) \<triangleright> App (Var f) (Var f) : TVar \<alpha>\<^sub>8 \<rightarrow> TVar \<alpha>\<^sub>8"
      unfolding cl by (rule example_5_2_i_ff)
  qed
qed

end

text \<open>The shape of the result of (1.1): every typing of \<open>(\<lambda>f.id)(\<lambda>x.x)\<close> in an environment
  monotype \<open>F\<close> has the type \<open>{f : A \<rightarrow> A}F\<close>.\<close>

lemma example_5_2_i_shape:
  assumes ty: "smono_env F \<triangleright> App (Lam f Id) (Lam x (Var x)) : TEnv F'"
  obtains A where "F' = \<lbrace>f : A \<rightarrow> A\<rbrace> F"
proof -
  from ty obtain C where tL: "smono_env F \<triangleright> Lam f Id : C \<rightarrow> TEnv F'"
    and tR: "smono_env F \<triangleright> Lam x (Var x) : C"
    by (auto elim: sdtyping_AppE)
  from tL obtain c m \<rho>' where e1: "smono_env F = SE (fmupd f c m) \<rho>'"
    and tId: "SE (fmupd f (smono C) m) \<rho>' \<triangleright> Id : TEnv F'"
    by (auto elim: sdtyping_LamE)
  from tId obtain g where B: "F' = sinst_env g (SE (fmupd f (smono C) m) \<rho>')"
    by (auto elim: sdtyping_IdE)
  from tR obtain m' \<rho>'' A' B' where CAB: "C = A' \<rightarrow> B'"
    and tV: "SE (fmupd x (smono A') m') \<rho>'' \<triangleright> Var x : B'"
    by (auto elim: sdtyping_LamE)
  from tV obtain \<sigma> h where lkx: "fmlookup (fmupd x (smono A') m') x = Some \<sigma>" and B\<sigma>: "B' = sinst h \<sigma>"
    by (auto elim: sdtyping_SE_VarE)
  from lkx have "\<sigma> = smono A'" by simp
  with B\<sigma> have "B' = A'" by simp
  with CAB have CA: "C = A' \<rightarrow> A'" by simp
  obtain mF \<rho>F where F: "F = Env mF \<rho>F" by (cases F)
  from F e1 have \<rho>': "\<rho>' = \<rho>F" and mm: "fmmap smono mF = fmupd f c m" by simp_all
  have "F' = \<lbrace>f : C\<rbrace> F"
  proof (rule env_eqI)
    show "erow F' = erow (\<lbrace>f : C\<rbrace> F)" using B \<rho>' F by simp
    fix y
    show "elookup F' y = elookup (\<lbrace>f : C\<rbrace> F) y"
    proof (cases "y = f")
      case True
      then show ?thesis using B by simp
    next
      case False
      have "fmlookup (fmmap smono mF) y = fmlookup m y" using mm False by simp
      then have lm: "fmlookup m y = map_option smono (fmlookup mF y)" by simp
      have "elookup F' y = map_option (sinst g) (fmlookup m y)" using B False by simp
      also have "\<dots> = fmlookup mF y" unfolding lm by (cases "fmlookup mF y") simp_all
      also have "\<dots> = elookup (\<lbrace>f : C\<rbrace> F) y" using F False by simp
      finally show ?thesis .
    qed
  qed
  with CA show ?thesis by (intro that[of A']) simp
qed

text \<open>The result of the example: infer terminates, and every run succeeds with a substitution
  that gives a typing of the term (Theorem 7).  Theorem 9 does not apply to the whole term, which
  has an environment composition; it applies to the two recursive calls of the case \<open>M \<circ> N\<close>,
  whose terms have none.  By Theorem 9, the result of (1.1) is more general than the typing of
  \<open>example_5_2_i_N\<close>; so the binding of \<open>f\<close> in \<open>\<rho>\<^sub>1\<theta>\<close> has the type \<open>\<beta> \<rightarrow> \<beta>\<close> for a type
  variable \<open>\<beta>\<close> not in \<open>\<rho>\<theta>\<close>, which is quantified, and (1.2) has the typing of
  \<open>example_5_2_i_ff\<close>.\<close>

lemma example_5_2_i_infer:
  assumes fx: "f \<noteq> x" and p\<rho>: "pvar \<rho> = {||}" and V: "Inr \<rho> |\<in>| V" "Inl \<alpha> |\<in>| V"
  shows "\<exists>r. infer {||} (Env fmempty \<rho>) (Comp (App (Var f) (Var f)) (App (Lam f Id) (Lam x (Var x))))
      (TVar \<alpha>) V r"
    and "infer {||} (Env fmempty \<rho>) (Comp (App (Var f) (Var f)) (App (Lam f Id) (Lam x (Var x))))
      (TVar \<alpha>) V r \<Longrightarrow> \<exists>\<theta> V'. r = Some (\<theta>, V') \<and>
      smono_env (snd \<theta> \<rho>) \<triangleright> Comp (App (Var f) (Var f)) (App (Lam f Id) (Lam x (Var x))) : fst \<theta> \<alpha>"
proof -
  let ?E = "Env fmempty \<rho>"
  let ?N = "App (Lam f Id) (Lam x (Var x))"
  let ?M = "App (Var f) (Var f)"
  have inv: "infer_inv {||} ?E (TVar \<alpha>) V" using V by (simp add: infer_inv_def)
  show "\<exists>r. infer {||} ?E (Comp ?M ?N) (TVar \<alpha>) V r" using inv by (rule Theorem_6)
  show "\<exists>\<theta> V'. r = Some (\<theta>, V') \<and> smono_env (snd \<theta> \<rho>) \<triangleright> Comp ?M ?N : fst \<theta> \<alpha>"
    if run: "infer {||} ?E (Comp ?M ?N) (TVar \<alpha>) V r"
  proof -
    from run obtain \<rho>\<^sub>1 r1 where \<rho>\<^sub>1: "Inr \<rho>\<^sub>1 |\<notin>| V" and p\<rho>\<^sub>1: "pvar \<rho>\<^sub>1 = {||}"
      and r1: "infer {||} ?E ?N (TEnv (Env fmempty \<rho>\<^sub>1)) (finsert (Inr \<rho>\<^sub>1) V) r1"
      and c1: "case r1 of None \<Rightarrow> r = None | Some (\<theta>\<^sub>1, V\<^sub>1) \<Rightarrow> (\<exists>r2.
         infer (comp_qvars {||} ?E \<theta>\<^sub>1 \<rho>\<^sub>1) (snd \<theta>\<^sub>1 \<rho>\<^sub>1) ?M (tsubst \<theta>\<^sub>1 (TVar \<alpha>)) V\<^sub>1 r2 \<and>
         r = map_option (\<lambda>(\<theta>\<^sub>2, V\<^sub>2). (\<theta>\<^sub>1 \<circ>\<^sub>s \<theta>\<^sub>2, V\<^sub>2)) r2)"
      by (rule infer_CompE_gen)
    have \<rho>\<rho>\<^sub>1: "\<rho> \<noteq> \<rho>\<^sub>1" using V \<rho>\<^sub>1 by auto
    let ?\<rho>\<^sub>3 = "EVar {|f, x|} 0"
    let ?G = "\<lbrace>f : TVar 0\<rbrace> \<lbrace>x : TVar 1\<rbrace> Env fmempty ?\<rho>\<^sub>3"
    let ?G' = "\<lbrace>f : TVar 2 \<rightarrow> TVar 2\<rbrace> \<lbrace>x : TVar 1\<rbrace> Env fmempty ?\<rho>\<^sub>3"
    let ?\<tau>a = "(fst id_subst, (snd id_subst)(\<rho> := ?G))"
    let ?\<tau> = "(fst ?\<tau>a, (snd ?\<tau>a)(\<rho>\<^sub>1 := ?G'))"
    have vG: "valid_env ?G" and vG': "valid_env ?G'" using fx by simp_all
    have va: "valid_subst ?\<tau>a" by (rule valid_subst_snd_upd[OF valid_id_subst vG]) (use p\<rho> in simp_all)
    have v\<tau>: "valid_subst ?\<tau>" by (rule valid_subst_snd_upd[OF va vG']) (use p\<rho>\<^sub>1 in simp_all)
    have As\<tau>: "\<forall>a \<in> fset {||}. Inl a \<notin> svar ?\<tau>" by simp
    have inv1: "infer_inv {||} ?E (TEnv (Env fmempty \<rho>\<^sub>1)) (finsert (Inr \<rho>\<^sub>1) V)"
      using inv \<rho>\<^sub>1 p\<rho>\<^sub>1 by (rule Comp_inv(1))
    have ty1: "sforall_set {||} (esubst ?\<tau> ?E) \<triangleright> ?N : tsubst ?\<tau> (TEnv (Env fmempty \<rho>\<^sub>1))"
    proof -
      have "smono_env ?G \<triangleright> ?N : TEnv ?G'" by (rule example_5_2_i_N) (use fx in simp_all)
      then show ?thesis using \<rho>\<rho>\<^sub>1 by (simp add: id_subst_def)
    qed
    have cfN: "comp_free ?N" by simp
    obtain \<theta>\<^sub>1 V\<^sub>1 \<mu>\<^sub>1 where r1S: "r1 = Some (\<theta>\<^sub>1, V\<^sub>1)" and v\<mu>1: "valid_subst \<mu>\<^sub>1"
      and m1: "\<forall>v \<in> (ftv_env ?E - Inl ` fset {||}) \<union> ftv (TEnv (Env fmempty \<rho>\<^sub>1)).
        vimg ?\<tau> v = tsubst \<mu>\<^sub>1 (vimg \<theta>\<^sub>1 v)"
      by (rule complete_forD[OF complete_comp_free[OF cfN] inv1 v\<tau> As\<tau> ty1 r1])
    have res1: "infer_res {||} ?E (TEnv (Env fmempty \<rho>\<^sub>1)) (finsert (Inr \<rho>\<^sub>1) V) \<theta>\<^sub>1 V\<^sub>1"
      using r1[unfolded r1S] inv1 refl by (rule infer_res_Some)
    have v\<theta>1: "valid_subst \<theta>\<^sub>1"
      and s1X: "svar \<theta>\<^sub>1 \<subseteq> (ftv_env ?E - Inl ` fset {||}) \<union> ftv (TEnv (Env fmempty \<rho>\<^sub>1)) \<union>
        (fset V\<^sub>1 - fset (finsert (Inr \<rho>\<^sub>1) V))"
      using res1 unfolding infer_res_def res_on_def by blast+
    have \<alpha>\<theta>1: "Inl \<alpha> \<notin> svar \<theta>\<^sub>1"
    proof -
      have "Inl \<alpha> \<notin> (ftv_env ?E - Inl ` fset {||}) \<union> ftv (TEnv (Env fmempty \<rho>\<^sub>1))" by simp
      moreover have "Inl \<alpha> \<in> fset (finsert (Inr \<rho>\<^sub>1) V)" using V by simp
      ultimately show ?thesis using s1X by blast
    qed
    have sound: "smono_env (snd \<theta>\<^sub>1 \<rho>) \<triangleright> ?N : TEnv (snd \<theta>\<^sub>1 \<rho>\<^sub>1)"
      using Theorem_7[OF r1[unfolded r1S] inv1] by (simp only: ssubst_sforall_empty_var tsubst_TEnv esubst_var)
    obtain A where sh: "snd \<theta>\<^sub>1 \<rho>\<^sub>1 = \<lbrace>f : A \<rightarrow> A\<rbrace> snd \<theta>\<^sub>1 \<rho>" using sound by (rule example_5_2_i_shape)
    have eG: "esubst \<mu>\<^sub>1 (snd \<theta>\<^sub>1 \<rho>) = ?G"
    proof -
      have "Inr \<rho> \<in> (ftv_env ?E - Inl ` fset {||}) \<union> ftv (TEnv (Env fmempty \<rho>\<^sub>1))" by simp
      with m1 have "vimg ?\<tau> (Inr \<rho>) = tsubst \<mu>\<^sub>1 (vimg \<theta>\<^sub>1 (Inr \<rho>))" by blast
      then show ?thesis using \<rho>\<rho>\<^sub>1 by (simp add: id_subst_def)
    qed
    have eG': "esubst \<mu>\<^sub>1 (snd \<theta>\<^sub>1 \<rho>\<^sub>1) = ?G'"
    proof -
      have "Inr \<rho>\<^sub>1 \<in> (ftv_env ?E - Inl ` fset {||}) \<union> ftv (TEnv (Env fmempty \<rho>\<^sub>1))" by simp
      with m1 have "vimg ?\<tau> (Inr \<rho>\<^sub>1) = tsubst \<mu>\<^sub>1 (vimg \<theta>\<^sub>1 (Inr \<rho>\<^sub>1))" by blast
      then show ?thesis by (simp add: id_subst_def)
    qed
    have vF: "valid_env (snd \<theta>\<^sub>1 \<rho>)" and vF1: "valid_env (snd \<theta>\<^sub>1 \<rho>\<^sub>1)"
      using v\<theta>1 by (simp_all add: valid_substD(2))
    have lkf: "elookup (snd \<theta>\<^sub>1 \<rho>\<^sub>1) f = Some (A \<rightarrow> A)" using sh by simp
    have "elookup (esubst \<mu>\<^sub>1 (snd \<theta>\<^sub>1 \<rho>\<^sub>1)) f = Some (tsubst \<mu>\<^sub>1 (A \<rightarrow> A))"
      using v\<mu>1 vF1 lkf by (rule elookup_esubst_valid)
    then have tA: "tsubst \<mu>\<^sub>1 A = TVar 2" using eG' by simp
    obtain \<beta> where A\<beta>: "A = TVar \<beta>" and \<mu>\<beta>: "fst \<mu>\<^sub>1 \<beta> = TVar 2"
    proof (cases A)
      case (TVar b)
      with tA show ?thesis by (intro that[of b]) simp_all
    next
      case (TEnv E')
      with tA show ?thesis by simp
    next
      case (TFun A1 A2)
      with tA show ?thesis by simp
    qed
    have \<beta>F: "Inl \<beta> \<notin> ftv_env (snd \<theta>\<^sub>1 \<rho>)"
    proof
      assume "Inl \<beta> \<in> ftv_env (snd \<theta>\<^sub>1 \<rho>)"
      with v\<mu>1 vF have sub: "ftv (vimg \<mu>\<^sub>1 (Inl \<beta>)) \<subseteq> ftv_env (esubst \<mu>\<^sub>1 (snd \<theta>\<^sub>1 \<rho>))"
        by (rule ftv_vimg_esubst)
      have "ftv (vimg \<mu>\<^sub>1 (Inl \<beta>)) = {Inl 2}" using \<mu>\<beta> by simp
      with sub eG have "Inl 2 \<in> ftv_env ?G" by simp
      then show False unfolding ftv_env_two[OF fx] by simp
    qed
    define Bs where "Bs = comp_qvars {||} ?E \<theta>\<^sub>1 \<rho>\<^sub>1"
    have fBs: "fset Bs = clos_vars (snd \<theta>\<^sub>1 \<rho>\<^sub>1) ({b. Inl b \<in> ftv_env (esubst \<theta>\<^sub>1 ?E)} - fset {||})"
      unfolding Bs_def by (rule fset_comp_qvars)
    have \<beta>Bs: "\<beta> \<in> fset Bs"
    proof -
      have "\<exists>!z. \<exists>B. elookup (snd \<theta>\<^sub>1 \<rho>\<^sub>1) z = Some B \<and> Inl \<beta> \<in> ftv B"
      proof (rule ex1I[of _ f])
        show "\<exists>B. elookup (snd \<theta>\<^sub>1 \<rho>\<^sub>1) f = Some B \<and> Inl \<beta> \<in> ftv B" using sh A\<beta> by simp
        fix z
        assume "\<exists>B. elookup (snd \<theta>\<^sub>1 \<rho>\<^sub>1) z = Some B \<and> Inl \<beta> \<in> ftv B"
        then obtain B where zB: "elookup (snd \<theta>\<^sub>1 \<rho>\<^sub>1) z = Some B" and \<beta>B: "Inl \<beta> \<in> ftv B" by blast
        show "z = f"
        proof (rule ccontr)
          assume "z \<noteq> f"
          then have fz: "f \<noteq> z" by blast
          have "elookup (snd \<theta>\<^sub>1 \<rho>) z = Some B" using sh fz zB by simp
          then have "ftv B \<subseteq> ftv_env (snd \<theta>\<^sub>1 \<rho>)" by (rule ftv_elookup_subset)
          with \<beta>B \<beta>F show False by blast
        qed
      qed
      then have "\<beta> \<in> clos_vars (snd \<theta>\<^sub>1 \<rho>\<^sub>1) ({b. Inl b \<in> ftv_env (esubst \<theta>\<^sub>1 ?E)} - fset {||})"
        using \<beta>F by (simp add: clos_vars_def)
      then show ?thesis using fBs by simp
    qed
    have \<alpha>F1: "Inl \<alpha> \<notin> ftv_env (snd \<theta>\<^sub>1 \<rho>\<^sub>1)"
    proof -
      have "ftv_env (snd \<theta>\<^sub>1 \<rho>\<^sub>1) \<subseteq> insert (Inr \<rho>\<^sub>1) (svar \<theta>\<^sub>1)" by (rule ftv_snd_svar)
      then show ?thesis using \<alpha>\<theta>1 by blast
    qed
    have \<alpha>Bs: "\<alpha> \<notin> fset Bs" using fBs \<alpha>F1 clos_vars_Ftv by blast
    have c1': "\<exists>r2. infer Bs (snd \<theta>\<^sub>1 \<rho>\<^sub>1) ?M (tsubst \<theta>\<^sub>1 (TVar \<alpha>)) V\<^sub>1 r2 \<and>
        r = map_option (\<lambda>(\<theta>\<^sub>2, V\<^sub>2). (\<theta>\<^sub>1 \<circ>\<^sub>s \<theta>\<^sub>2, V\<^sub>2)) r2"
      using c1[unfolded r1S] unfolding Bs_def by (simp only: option.case prod.case)
    then obtain r2 where r2: "infer Bs (snd \<theta>\<^sub>1 \<rho>\<^sub>1) ?M (tsubst \<theta>\<^sub>1 (TVar \<alpha>)) V\<^sub>1 r2"
      and rr: "r = map_option (\<lambda>(\<theta>\<^sub>2, V\<^sub>2). (\<theta>\<^sub>1 \<circ>\<^sub>s \<theta>\<^sub>2, V\<^sub>2)) r2"
      by blast
    have inv2: "infer_inv Bs (snd \<theta>\<^sub>1 \<rho>\<^sub>1) (tsubst \<theta>\<^sub>1 (TVar \<alpha>)) V\<^sub>1"
      using Comp_inv(2)[OF inv \<rho>\<^sub>1 p\<rho>\<^sub>1 res1] unfolding Bs_def .
    let ?\<tau>2 = "((fst id_subst)(\<alpha> := TVar \<alpha> \<rightarrow> TVar \<alpha>), snd id_subst)"
    have v2: "valid_subst ?\<tau>2" by (rule valid_subst_fst[where S = "{\<alpha>}", OF valid_id_subst]) simp_all
    have s2: "svar ?\<tau>2 \<subseteq> {Inl \<alpha>}"
    proof -
      have "svar ?\<tau>2 \<subseteq> svar id_subst \<union> Inl ` {\<alpha>} \<union>
          (\<Union>b \<in> {\<alpha>}. ftv (((fst id_subst)(\<alpha> := TVar \<alpha> \<rightarrow> TVar \<alpha>)) b))"
        by (rule svar_fst_upd) simp
      moreover have "svar id_subst = {}" by (simp add: svar_def sdom_def id_subst_def)
      ultimately show ?thesis by auto
    qed
    have As2: "\<forall>b \<in> fset Bs. Inl b \<notin> svar ?\<tau>2" using s2 \<alpha>Bs by auto
    have eF1: "esubst ?\<tau>2 (snd \<theta>\<^sub>1 \<rho>\<^sub>1) = snd \<theta>\<^sub>1 \<rho>\<^sub>1"
    proof -
      have "esubst ?\<tau>2 (snd \<theta>\<^sub>1 \<rho>\<^sub>1) = esubst id_subst (snd \<theta>\<^sub>1 \<rho>\<^sub>1)"
      proof (rule sagree_esubst, intro ballI)
        fix w
        assume "w \<in> ftv_env (snd \<theta>\<^sub>1 \<rho>\<^sub>1)"
        then have "w \<noteq> Inl \<alpha>" using \<alpha>F1 by blast
        then show "vimg ?\<tau>2 w = vimg id_subst w" by (cases w) auto
      qed
      then show ?thesis by simp
    qed
    have t\<alpha>: "tsubst \<theta>\<^sub>1 (TVar \<alpha>) = TVar \<alpha>"
    proof -
      have "Inl \<alpha> \<notin> sdom \<theta>\<^sub>1" using \<alpha>\<theta>1 sdom_subset_svar by blast
      then show ?thesis by (simp add: in_sdom_vimg)
    qed
    have t\<alpha>2: "tsubst ?\<tau>2 (TVar \<alpha>) = TVar \<alpha> \<rightarrow> TVar \<alpha>" by simp
    have ty2: "sforall_set Bs (esubst ?\<tau>2 (snd \<theta>\<^sub>1 \<rho>\<^sub>1)) \<triangleright> ?M : tsubst ?\<tau>2 (tsubst \<theta>\<^sub>1 (TVar \<alpha>))"
    proof -
      obtain m\<^sub>0 \<rho>' where e0: "sforall_set Bs (snd \<theta>\<^sub>1 \<rho>) = SE m\<^sub>0 \<rho>'"
        by (cases "sforall_set Bs (snd \<theta>\<^sub>1 \<rho>)")
      let ?\<sigma> = "sclose_map (\<lambda>\<alpha>. if \<alpha> |\<in>| Bs then Some \<alpha> else None) (smono (TVar \<beta> \<rightarrow> TVar \<beta>))"
      have eS: "sforall_set Bs (snd \<theta>\<^sub>1 \<rho>\<^sub>1) = SE (fmupd f ?\<sigma> m\<^sub>0) \<rho>'"
        unfolding sh A\<beta> using e0 by (rule sforall_set_ext)
      have \<sigma>: "?\<sigma> = SFun (SBnd \<beta>) (SBnd \<beta>)" using \<beta>Bs by simp
      have vS: "valid_senv (SE (fmupd f ?\<sigma> m\<^sub>0) \<rho>')"
      proof -
        have "valid_senv (sforall_set Bs (snd \<theta>\<^sub>1 \<rho>\<^sub>1))" using vF1 by simp
        then show ?thesis by (simp only: eS)
      qed
      have t1: "SE (fmupd f ?\<sigma> m\<^sub>0) \<rho>' \<triangleright> Var f : sinst (\<lambda>_. TVar \<alpha> \<rightarrow> TVar \<alpha>) ?\<sigma>"
        by (rule sdtyping.Var) (use vS in simp_all)
      have t2: "SE (fmupd f ?\<sigma> m\<^sub>0) \<rho>' \<triangleright> Var f : sinst (\<lambda>_. TVar \<alpha>) ?\<sigma>"
        by (rule sdtyping.Var) (use vS in simp_all)
      have t1': "SE (fmupd f ?\<sigma> m\<^sub>0) \<rho>' \<triangleright> Var f : (TVar \<alpha> \<rightarrow> TVar \<alpha>) \<rightarrow> (TVar \<alpha> \<rightarrow> TVar \<alpha>)"
        using t1 by (simp only: \<sigma> sinst.simps)
      have t2': "SE (fmupd f ?\<sigma> m\<^sub>0) \<rho>' \<triangleright> Var f : TVar \<alpha> \<rightarrow> TVar \<alpha>"
        using t2 by (simp only: \<sigma> sinst.simps)
      have "SE (fmupd f ?\<sigma> m\<^sub>0) \<rho>' \<triangleright> App (Var f) (Var f) : TVar \<alpha> \<rightarrow> TVar \<alpha>"
        using t1' t2' by (rule sdtyping.App)
      then show ?thesis by (simp only: eF1 t\<alpha> t\<alpha>2 eS)
    qed
    have cfM: "comp_free ?M" by simp
    obtain \<theta>\<^sub>2 V\<^sub>2 \<mu>\<^sub>2 where r2S: "r2 = Some (\<theta>\<^sub>2, V\<^sub>2)" and "valid_subst \<mu>\<^sub>2"
      and "\<forall>v \<in> (ftv_env (snd \<theta>\<^sub>1 \<rho>\<^sub>1) - Inl ` fset Bs) \<union> ftv (tsubst \<theta>\<^sub>1 (TVar \<alpha>)).
        vimg ?\<tau>2 v = tsubst \<mu>\<^sub>2 (vimg \<theta>\<^sub>2 v)"
      by (rule complete_forD[OF complete_comp_free[OF cfM] inv2 v2 As2 ty2 r2])
    have rS: "r = Some (\<theta>\<^sub>1 \<circ>\<^sub>s \<theta>\<^sub>2, V\<^sub>2)" using rr r2S by simp
    have "ssubst_env (\<theta>\<^sub>1 \<circ>\<^sub>s \<theta>\<^sub>2) (sforall_set {||} ?E) \<triangleright> Comp ?M ?N : tsubst (\<theta>\<^sub>1 \<circ>\<^sub>s \<theta>\<^sub>2) (TVar \<alpha>)"
      using run[unfolded rS] inv by (rule Theorem_7)
    then have "smono_env (snd (\<theta>\<^sub>1 \<circ>\<^sub>s \<theta>\<^sub>2) \<rho>) \<triangleright> Comp ?M ?N : fst (\<theta>\<^sub>1 \<circ>\<^sub>s \<theta>\<^sub>2) \<alpha>"
      by (simp only: ssubst_sforall_empty_var tsubst_TVar')
    with rS show ?thesis by blast
  qed
qed

subsection \<open>Example (ii)\<close>

text \<open>Example (ii): the term \<open>(f f) \<circ> g\<close> has no typing in an environment monotype, since the
  type of \<open>g\<close> in it has no type variable outside it, so the closure is a monotype and \<open>f f\<close>
  has no type there.  So every run of infer on it fails (Theorem 7), and there is a run
  (Theorem 6).\<close>

lemma example_5_2_ii_untypable: "\<not> smono_env G \<triangleright> Comp (App (Var f) (Var f)) (Var g) : T"
proof
  assume "smono_env G \<triangleright> Comp (App (Var f) (Var f)) (Var g) : T"
  then obtain H where tg: "smono_env G \<triangleright> Var g : TEnv H"
    and tff: "closure H (Ftv_env (smono_env G)) \<triangleright> App (Var f) (Var f) : T"
    by (auto elim: sdtyping_CompE)
  obtain m \<rho> where G: "G = Env m \<rho>" by (cases G)
  from G tg have "SE (fmmap smono m) \<rho> \<triangleright> Var g : TEnv H" by simp
  then obtain \<sigma> h where lk: "fmlookup (fmmap smono m) g = Some \<sigma>" and H\<sigma>: "TEnv H = sinst h \<sigma>"
    by (auto elim: sdtyping_SE_VarE)
  from lk obtain Tg where Tg: "fmlookup m g = Some Tg" and \<sigma>: "\<sigma> = smono Tg"
    by (cases "fmlookup m g") auto
  have "elookup G g = Some (TEnv H)" using G Tg \<sigma> H\<sigma> by simp
  then have fH: "ftv (TEnv H) \<subseteq> ftv_env G" by (rule ftv_elookup_subset)
  have cv: "clos_vars H (Ftv_env (smono_env G)) = {}"
  proof -
    have False if a: "a \<in> clos_vars H (Ftv_env (smono_env G))" for a
    proof -
      have "Inl a \<in> ftv_env H" using a by (rule clos_vars_Ftv)
      with fH have "a \<in> Ftv_env (smono_env G)" by (auto simp: Ftv_env_smono)
      with a show False by (simp add: clos_vars_def)
    qed
    then show ?thesis by blast
  qed
  have "closure H (Ftv_env (smono_env G)) = smono_env H"
    unfolding closure_sforall_set cv Abs_fset_empty by simp
  with tff have "smono_env H \<triangleright> App (Var f) (Var f) : T" by simp
  with mono_self_app_untypable show False by blast
qed

lemma example_5_2_ii:
  assumes V: "Inr \<rho> |\<in>| V" "Inl \<alpha> |\<in>| V"
  shows "\<exists>r. infer {||} (Env fmempty \<rho>) (Comp (App (Var f) (Var f)) (Var g)) (TVar \<alpha>) V r"
    and "infer {||} (Env fmempty \<rho>) (Comp (App (Var f) (Var f)) (Var g)) (TVar \<alpha>) V r \<Longrightarrow> r = None"
proof -
  have inv: "infer_inv {||} (Env fmempty \<rho>) (TVar \<alpha>) V" using V by (simp add: infer_inv_def)
  show "\<exists>r. infer {||} (Env fmempty \<rho>) (Comp (App (Var f) (Var f)) (Var g)) (TVar \<alpha>) V r"
    using inv by (rule Theorem_6)
  show "r = None" if run: "infer {||} (Env fmempty \<rho>) (Comp (App (Var f) (Var f)) (Var g)) (TVar \<alpha>) V r"
  proof (cases r)
    case (Some p)
    obtain \<theta> V' where p: "p = (\<theta>, V')" by (cases p)
    have "ssubst_env \<theta> (sforall_set {||} (Env fmempty \<rho>)) \<triangleright> Comp (App (Var f) (Var f)) (Var g) :
        tsubst \<theta> (TVar \<alpha>)"
      using run[unfolded Some p] inv by (rule Theorem_7)
    then have "smono_env (snd \<theta> \<rho>) \<triangleright> Comp (App (Var f) (Var f)) (Var g) : fst \<theta> \<alpha>"
      by (simp only: ssubst_sforall_empty_var tsubst_TVar')
    with example_5_2_ii_untypable show ?thesis by blast
  qed simp
qed

subsection \<open>The printed algorithm on the term of note G21\<close>

text \<open>Note G21 says that the algorithm infer of Definition 25 with the printed closure also
  succeeds on the term \<open>M\<^sub>0 = (f g) \<circ> N\<^sub>0\<close> of its counterexample, with
  \<open>N\<^sub>0 = (\<lambda>w.((w/f)\<cdot>((w/g)\<cdot>id)))(\<lambda>u.u)\<close>, in the context \<open>\<epsilon>\<^sub>0 = {w : \<delta>\<^sub>1}{u : \<delta>\<^sub>2}{f : \<delta>\<^sub>3}{g : \<delta>\<^sub>4}\<rho>\<close>
  (theory \<open>Subject_Reduction\<close>).  With the printed closure, the quantified set of the case
  \<open>M \<circ> N\<close> is \<open>Ftv(\<rho>\<theta>\<^sub>1) - (Ftv(E\<theta>\<^sub>1) - {\<alpha>\<^sub>1, \<dots>, \<alpha>\<^sub>n})\<close>, of the general type variables (note G32);
  \<open>infer_printed\<close> is infer with this set, and its other cases are those of infer.  It succeeds
  on \<open>M\<^sub>0\<close>: the type variable of the bindings of \<open>f\<close>, \<open>g\<close> and \<open>w\<close> in the result of \<open>N\<^sub>0\<close> is
  quantified, although it occurs in three bindings.  infer fails on \<open>M\<^sub>0\<close>, since \<open>M\<^sub>0\<close> has no
  \<open>\<turnstile>\<close>-type (Theorem 8 and \<open>G21_M0_untypable\<close>).\<close>

abbreviation comp_qvars_printed :: "tvar fset \<Rightarrow> envty \<Rightarrow> subst \<Rightarrow> evar \<Rightarrow> tvar fset" where
  "comp_qvars_printed As E \<theta>\<^sub>1 \<rho> \<equiv>
     Abs_fset ({\<beta>. Inl \<beta> \<in> ftv_env (snd \<theta>\<^sub>1 \<rho>)} - ({\<beta>. Inl \<beta> \<in> ftv_env (esubst \<theta>\<^sub>1 E)} - fset As))"

lemma fset_comp_qvars_printed:
  "fset (comp_qvars_printed As E \<theta>\<^sub>1 \<rho>) =
     {\<beta>. Inl \<beta> \<in> ftv_env (snd \<theta>\<^sub>1 \<rho>)} - ({\<beta>. Inl \<beta> \<in> ftv_env (esubst \<theta>\<^sub>1 E)} - fset As)"
proof -
  have "finite {\<beta>. Inl \<beta> \<in> ftv_env (snd \<theta>\<^sub>1 \<rho>)}" using finite_ftv_env by (rule finite_Inl_vimage)
  then have "finite ({\<beta>. Inl \<beta> \<in> ftv_env (snd \<theta>\<^sub>1 \<rho>)} - ({\<beta>. Inl \<beta> \<in> ftv_env (esubst \<theta>\<^sub>1 E)} - fset As))"
    by (rule finite_Diff)
  then show ?thesis by (simp add: Abs_fset_inverse)
qed

inductive infer_printed :: "tvar fset \<Rightarrow> envty \<Rightarrow> trm \<Rightarrow> ty \<Rightarrow> (tvar + evar) fset \<Rightarrow>
    (subst \<times> (tvar + evar) fset) option \<Rightarrow> bool" where
  Var: "inj_on h (fset As) \<Longrightarrow> (\<forall>\<alpha> \<in> fset As. Inl (h \<alpha>) |\<notin>| V) \<Longrightarrow> Inr \<rho> |\<notin>| V \<Longrightarrow>
    pvar \<rho> = {|x|} \<Longrightarrow>
    unify (TEnv (esubst (qsubst (fset As) (\<lambda>\<alpha>. TVar (h \<alpha>))) E)) (TEnv (\<lbrace>x : A\<rbrace> Env fmempty \<rho>))
      (finsert (Inr \<rho>) (V |\<union>| (\<lambda>\<alpha>. Inl (h \<alpha>)) |`| As)) r \<Longrightarrow>
    infer_printed As E (Var x) A V r"
| App: "Inl \<alpha> |\<notin>| V \<Longrightarrow> infer_printed As E M (TVar \<alpha> \<rightarrow> B) (finsert (Inl \<alpha>) V) (Some (\<theta>\<^sub>1, V\<^sub>1)) \<Longrightarrow>
    infer_printed As (esubst \<theta>\<^sub>1 E) N (fst \<theta>\<^sub>1 \<alpha>) V\<^sub>1 r \<Longrightarrow>
    infer_printed As E (App M N) B V (map_option (\<lambda>(\<theta>\<^sub>2, V\<^sub>2). (\<theta>\<^sub>1 \<circ>\<^sub>s \<theta>\<^sub>2, V\<^sub>2)) r)"
| App_fail: "Inl \<alpha> |\<notin>| V \<Longrightarrow> infer_printed As E M (TVar \<alpha> \<rightarrow> B) (finsert (Inl \<alpha>) V) None \<Longrightarrow>
    infer_printed As E (App M N) B V None"
| LamB: "elookup E x = Some A\<^sub>0 \<Longrightarrow> Inl \<alpha> |\<notin>| V \<Longrightarrow> Inl \<beta> |\<notin>| V \<Longrightarrow> \<alpha> \<noteq> \<beta> \<Longrightarrow>
    infer_printed As (\<lbrace>x : TVar \<alpha>\<rbrace> env_drop x E) M (TVar \<beta>) (finsert (Inl \<alpha>) (finsert (Inl \<beta>) V))
      (Some (\<theta>\<^sub>1, V\<^sub>1)) \<Longrightarrow>
    unify (tsubst \<theta>\<^sub>1 C) (tsubst \<theta>\<^sub>1 (TVar \<alpha> \<rightarrow> TVar \<beta>)) V\<^sub>1 r \<Longrightarrow>
    infer_printed As E (Lam x M) C V (map_option (\<lambda>(\<theta>\<^sub>2, V\<^sub>2). (\<theta>\<^sub>1 \<circ>\<^sub>s \<theta>\<^sub>2, V\<^sub>2)) r)"
| LamB_fail: "elookup E x = Some A\<^sub>0 \<Longrightarrow> Inl \<alpha> |\<notin>| V \<Longrightarrow> Inl \<beta> |\<notin>| V \<Longrightarrow> \<alpha> \<noteq> \<beta> \<Longrightarrow>
    infer_printed As (\<lbrace>x : TVar \<alpha>\<rbrace> env_drop x E) M (TVar \<beta>) (finsert (Inl \<alpha>) (finsert (Inl \<beta>) V)) None \<Longrightarrow>
    infer_printed As E (Lam x M) C V None"
| LamP: "elookup E x = None \<Longrightarrow> x |\<in>| pvar (erow E) \<Longrightarrow> infer_printed As E (Lam x M) C V None"
| LamU: "elookup E x = None \<Longrightarrow> x |\<notin>| pvar (erow E) \<Longrightarrow>
    Inl \<alpha> |\<notin>| V \<Longrightarrow> Inl \<beta> |\<notin>| V \<Longrightarrow> Inl \<gamma> |\<notin>| V \<Longrightarrow> \<alpha> \<noteq> \<beta> \<Longrightarrow> \<alpha> \<noteq> \<gamma> \<Longrightarrow> \<beta> \<noteq> \<gamma> \<Longrightarrow>
    Inr \<rho> |\<notin>| V \<Longrightarrow> pvar \<rho> = finsert x (pvar (erow E)) \<Longrightarrow>
    \<sigma> = esingle (erow E) (\<lbrace>x : TVar \<gamma>\<rbrace> Env fmempty \<rho>) \<Longrightarrow>
    infer_printed As (\<lbrace>x : TVar \<alpha>\<rbrace> env_drop x (esubst \<sigma> E)) M (TVar \<beta>)
      (finsert (Inl \<alpha>) (finsert (Inl \<beta>) (finsert (Inl \<gamma>) (finsert (Inr \<rho>) V)))) (Some (\<theta>\<^sub>1, V\<^sub>1)) \<Longrightarrow>
    unify (tsubst \<theta>\<^sub>1 (tsubst \<sigma> C)) (tsubst \<theta>\<^sub>1 (TVar \<alpha> \<rightarrow> TVar \<beta>)) V\<^sub>1 r \<Longrightarrow>
    infer_printed As E (Lam x M) C V (map_option (\<lambda>(\<theta>\<^sub>2, V\<^sub>2). (\<sigma> \<circ>\<^sub>s \<theta>\<^sub>1 \<circ>\<^sub>s \<theta>\<^sub>2, V\<^sub>2)) r)"
| LamU_fail: "elookup E x = None \<Longrightarrow> x |\<notin>| pvar (erow E) \<Longrightarrow>
    Inl \<alpha> |\<notin>| V \<Longrightarrow> Inl \<beta> |\<notin>| V \<Longrightarrow> Inl \<gamma> |\<notin>| V \<Longrightarrow> \<alpha> \<noteq> \<beta> \<Longrightarrow> \<alpha> \<noteq> \<gamma> \<Longrightarrow> \<beta> \<noteq> \<gamma> \<Longrightarrow>
    Inr \<rho> |\<notin>| V \<Longrightarrow> pvar \<rho> = finsert x (pvar (erow E)) \<Longrightarrow>
    \<sigma> = esingle (erow E) (\<lbrace>x : TVar \<gamma>\<rbrace> Env fmempty \<rho>) \<Longrightarrow>
    infer_printed As (\<lbrace>x : TVar \<alpha>\<rbrace> env_drop x (esubst \<sigma> E)) M (TVar \<beta>)
      (finsert (Inl \<alpha>) (finsert (Inl \<beta>) (finsert (Inl \<gamma>) (finsert (Inr \<rho>) V)))) None \<Longrightarrow>
    infer_printed As E (Lam x M) C V None"
| Id: "inj_on h (fset As) \<Longrightarrow> (\<forall>\<alpha> \<in> fset As. Inl (h \<alpha>) |\<notin>| V) \<Longrightarrow>
    unify (TEnv (esubst (qsubst (fset As) (\<lambda>\<alpha>. TVar (h \<alpha>))) E)) A (V |\<union>| (\<lambda>\<alpha>. Inl (h \<alpha>)) |`| As) r \<Longrightarrow>
    infer_printed As E Id A V r"
| Comp: "Inr \<rho> |\<notin>| V \<Longrightarrow> pvar \<rho> = {||} \<Longrightarrow>
    infer_printed As E N (TEnv (Env fmempty \<rho>)) (finsert (Inr \<rho>) V) (Some (\<theta>\<^sub>1, V\<^sub>1)) \<Longrightarrow>
    infer_printed (comp_qvars_printed As E \<theta>\<^sub>1 \<rho>)
      (snd \<theta>\<^sub>1 \<rho>) M (tsubst \<theta>\<^sub>1 B) V\<^sub>1 r \<Longrightarrow>
    infer_printed As E (Comp M N) B V (map_option (\<lambda>(\<theta>\<^sub>2, V\<^sub>2). (\<theta>\<^sub>1 \<circ>\<^sub>s \<theta>\<^sub>2, V\<^sub>2)) r)"
| Comp_fail: "Inr \<rho> |\<notin>| V \<Longrightarrow> pvar \<rho> = {||} \<Longrightarrow>
    infer_printed As E N (TEnv (Env fmempty \<rho>)) (finsert (Inr \<rho>) V) None \<Longrightarrow>
    infer_printed As E (Comp M N) B V None"
| Extn: "Inl \<alpha> |\<notin>| V \<Longrightarrow> Inl \<gamma> |\<notin>| V \<Longrightarrow> \<alpha> \<noteq> \<gamma> \<Longrightarrow> Inr \<rho> |\<notin>| V \<Longrightarrow> pvar \<rho> = {|x|} \<Longrightarrow>
    infer_printed As E M (TVar \<alpha>) (finsert (Inl \<alpha>) (finsert (Inl \<gamma>) (finsert (Inr \<rho>) V))) (Some (\<theta>\<^sub>1, V\<^sub>1)) \<Longrightarrow>
    infer_printed As (esubst \<theta>\<^sub>1 E) N (TEnv (\<lbrace>x : TVar \<gamma>\<rbrace> Env fmempty \<rho>)) V\<^sub>1 (Some (\<theta>\<^sub>2, V\<^sub>2)) \<Longrightarrow>
    unify (tsubst \<theta>\<^sub>2 (tsubst \<theta>\<^sub>1 A)) (TEnv (\<lbrace>x : tsubst \<theta>\<^sub>2 (fst \<theta>\<^sub>1 \<alpha>)\<rbrace> snd \<theta>\<^sub>2 \<rho>)) V\<^sub>2 r \<Longrightarrow>
    infer_printed As E (Extn M x N) A V (map_option (\<lambda>(\<theta>\<^sub>3, V\<^sub>3). (\<theta>\<^sub>1 \<circ>\<^sub>s \<theta>\<^sub>2 \<circ>\<^sub>s \<theta>\<^sub>3, V\<^sub>3)) r)"
| Extn_fail1: "Inl \<alpha> |\<notin>| V \<Longrightarrow> Inl \<gamma> |\<notin>| V \<Longrightarrow> \<alpha> \<noteq> \<gamma> \<Longrightarrow> Inr \<rho> |\<notin>| V \<Longrightarrow> pvar \<rho> = {|x|} \<Longrightarrow>
    infer_printed As E M (TVar \<alpha>) (finsert (Inl \<alpha>) (finsert (Inl \<gamma>) (finsert (Inr \<rho>) V))) None \<Longrightarrow>
    infer_printed As E (Extn M x N) A V None"
| Extn_fail2: "Inl \<alpha> |\<notin>| V \<Longrightarrow> Inl \<gamma> |\<notin>| V \<Longrightarrow> \<alpha> \<noteq> \<gamma> \<Longrightarrow> Inr \<rho> |\<notin>| V \<Longrightarrow> pvar \<rho> = {|x|} \<Longrightarrow>
    infer_printed As E M (TVar \<alpha>) (finsert (Inl \<alpha>) (finsert (Inl \<gamma>) (finsert (Inr \<rho>) V))) (Some (\<theta>\<^sub>1, V\<^sub>1)) \<Longrightarrow>
    infer_printed As (esubst \<theta>\<^sub>1 E) N (TEnv (\<lbrace>x : TVar \<gamma>\<rbrace> Env fmempty \<rho>)) V\<^sub>1 None \<Longrightarrow>
    infer_printed As E (Extn M x N) A V None"

text \<open>On terms without environment composition, the two algorithms agree.\<close>

lemma infer_printed_infer: "infer_printed As E M A V r \<Longrightarrow> comp_free M \<Longrightarrow> infer As E M A V r"
proof (induction rule: infer_printed.induct)
  case Var
  show ?case
    by (rule infer.Var[OF Var.hyps(1-5)])
next
  case App
  show ?case
    by (rule infer.App[OF App.hyps(1) App.IH(1)[OF conjunct1[OF App.prems[simplified]]] App.IH(2)[OF conjunct2[OF App.prems[simplified]]]])
next
  case App_fail
  show ?case
    by (rule infer.App_fail[OF App_fail.hyps(1) App_fail.IH[OF conjunct1[OF App_fail.prems[simplified]]]])
next
  case LamB
  show ?case
    by (rule infer.LamB[OF LamB.hyps(1-4) LamB.IH[OF LamB.prems[simplified]] LamB.hyps(6)])
next
  case LamB_fail
  show ?case
    by (rule infer.LamB_fail[OF LamB_fail.hyps(1-4) LamB_fail.IH[OF LamB_fail.prems[simplified]]])
next
  case LamP
  show ?case
    by (rule infer.LamP[OF LamP.hyps(1-2)])
next
  case LamU
  show ?case
    by (rule infer.LamU[OF LamU.hyps(1-11) LamU.IH[OF LamU.prems[simplified]] LamU.hyps(13)])
next
  case LamU_fail
  show ?case
    by (rule infer.LamU_fail[OF LamU_fail.hyps(1-11) LamU_fail.IH[OF LamU_fail.prems[simplified]]])
next
  case Id
  show ?case
    by (rule infer.Id[OF Id.hyps(1-3)])
next
  case Comp
  then show ?case by simp
next
  case Comp_fail
  then show ?case by simp
next
  case Extn
  show ?case
    by (rule infer.Extn[OF Extn.hyps(1-5) Extn.IH(1)[OF conjunct1[OF Extn.prems[simplified]]] Extn.IH(2)[OF conjunct2[OF Extn.prems[simplified]]] Extn.hyps(8)])
next
  case Extn_fail1
  show ?case
    by (rule infer.Extn_fail1[OF Extn_fail1.hyps(1-5) Extn_fail1.IH[OF conjunct1[OF Extn_fail1.prems[simplified]]]])
next
  case Extn_fail2
  show ?case
    by (rule infer.Extn_fail2[OF Extn_fail2.hyps(1-5) Extn_fail2.IH(1)[OF conjunct1[OF Extn_fail2.prems[simplified]]] Extn_fail2.IH(2)[OF conjunct2[OF Extn_fail2.prems[simplified]]]])
qed

lemma infer_infer_printed: "infer As E M A V r \<Longrightarrow> comp_free M \<Longrightarrow> infer_printed As E M A V r"
proof (induction rule: infer.induct)
  case Var
  show ?case
    by (rule infer_printed.Var[OF Var.hyps(1-5)])
next
  case App
  show ?case
    by (rule infer_printed.App[OF App.hyps(1) App.IH(1)[OF conjunct1[OF App.prems[simplified]]] App.IH(2)[OF conjunct2[OF App.prems[simplified]]]])
next
  case App_fail
  show ?case
    by (rule infer_printed.App_fail[OF App_fail.hyps(1) App_fail.IH[OF conjunct1[OF App_fail.prems[simplified]]]])
next
  case LamB
  show ?case
    by (rule infer_printed.LamB[OF LamB.hyps(1-4) LamB.IH[OF LamB.prems[simplified]] LamB.hyps(6)])
next
  case LamB_fail
  show ?case
    by (rule infer_printed.LamB_fail[OF LamB_fail.hyps(1-4) LamB_fail.IH[OF LamB_fail.prems[simplified]]])
next
  case LamP
  show ?case
    by (rule infer_printed.LamP[OF LamP.hyps(1-2)])
next
  case LamU
  show ?case
    by (rule infer_printed.LamU[OF LamU.hyps(1-11) LamU.IH[OF LamU.prems[simplified]] LamU.hyps(13)])
next
  case LamU_fail
  show ?case
    by (rule infer_printed.LamU_fail[OF LamU_fail.hyps(1-11) LamU_fail.IH[OF LamU_fail.prems[simplified]]])
next
  case Id
  show ?case
    by (rule infer_printed.Id[OF Id.hyps(1-3)])
next
  case Comp
  then show ?case by simp
next
  case Comp_fail
  then show ?case by simp
next
  case Extn
  show ?case
    by (rule infer_printed.Extn[OF Extn.hyps(1-5) Extn.IH(1)[OF conjunct1[OF Extn.prems[simplified]]] Extn.IH(2)[OF conjunct2[OF Extn.prems[simplified]]] Extn.hyps(8)])
next
  case Extn_fail1
  show ?case
    by (rule infer_printed.Extn_fail1[OF Extn_fail1.hyps(1-5) Extn_fail1.IH[OF conjunct1[OF Extn_fail1.prems[simplified]]]])
next
  case Extn_fail2
  show ?case
    by (rule infer_printed.Extn_fail2[OF Extn_fail2.hyps(1-5) Extn_fail2.IH(1)[OF conjunct1[OF Extn_fail2.prems[simplified]]] Extn_fail2.IH(2)[OF conjunct2[OF Extn_fail2.prems[simplified]]]])
qed

lemma infer_printed_comp_free:
  assumes "comp_free M"
  shows "infer_printed As E M A V r \<longleftrightarrow> infer As E M A V r"
  using infer_printed_infer infer_infer_printed assms by blast

lemma infer_printed_CompE_gen:
  assumes run: "infer_printed As E (Comp M N) B V r"
  obtains \<rho> r1 where "Inr \<rho> |\<notin>| V" "pvar \<rho> = {||}"
    "infer_printed As E N (TEnv (Env fmempty \<rho>)) (finsert (Inr \<rho>) V) r1"
    "case r1 of None \<Rightarrow> r = None | Some (\<theta>\<^sub>1, V\<^sub>1) \<Rightarrow> (\<exists>r2.
       infer_printed (comp_qvars_printed As E \<theta>\<^sub>1 \<rho>) (snd \<theta>\<^sub>1 \<rho>) M (tsubst \<theta>\<^sub>1 B) V\<^sub>1 r2 \<and>
       r = map_option (\<lambda>(\<theta>\<^sub>2, V\<^sub>2). (\<theta>\<^sub>1 \<circ>\<^sub>s \<theta>\<^sub>2, V\<^sub>2)) r2)"
  using run
proof (cases rule: infer_printed.cases)
  case (Comp \<rho> \<theta>\<^sub>1 V\<^sub>1 r2)
  show ?thesis
  proof (rule that[of \<rho> "Some (\<theta>\<^sub>1, V\<^sub>1)"])
    show "Inr \<rho> |\<notin>| V" "pvar \<rho> = {||}" using Comp by simp_all
    show "infer_printed As E N (TEnv (Env fmempty \<rho>)) (finsert (Inr \<rho>) V) (Some (\<theta>\<^sub>1, V\<^sub>1))"
      using Comp by simp
    have h2: "infer_printed (comp_qvars_printed As E \<theta>\<^sub>1 \<rho>) (snd \<theta>\<^sub>1 \<rho>) M (tsubst \<theta>\<^sub>1 B) V\<^sub>1 r2 \<and>
        r = map_option (\<lambda>(\<theta>\<^sub>2, V\<^sub>2). (\<theta>\<^sub>1 \<circ>\<^sub>s \<theta>\<^sub>2, V\<^sub>2)) r2"
      using Comp by simp
    show "case Some (\<theta>\<^sub>1, V\<^sub>1) of None \<Rightarrow> r = None | Some (\<theta>\<^sub>1, V\<^sub>1) \<Rightarrow> (\<exists>r2.
       infer_printed (comp_qvars_printed As E \<theta>\<^sub>1 \<rho>) (snd \<theta>\<^sub>1 \<rho>) M (tsubst \<theta>\<^sub>1 B) V\<^sub>1 r2 \<and>
       r = map_option (\<lambda>(\<theta>\<^sub>2, V\<^sub>2). (\<theta>\<^sub>1 \<circ>\<^sub>s \<theta>\<^sub>2, V\<^sub>2)) r2)"
      by (simp only: option.case prod.case, rule exI[of _ r2], rule h2)
  qed
next
  case (Comp_fail \<rho>)
  show ?thesis
  proof (rule that[of \<rho> None])
    show "Inr \<rho> |\<notin>| V" "pvar \<rho> = {||}" using Comp_fail by simp_all
    show "infer_printed As E N (TEnv (Env fmempty \<rho>)) (finsert (Inr \<rho>) V) None" using Comp_fail by simp
    show "case None of None \<Rightarrow> r = None | Some (\<theta>\<^sub>1, V\<^sub>1) \<Rightarrow> (\<exists>r2.
       infer_printed (comp_qvars_printed As E \<theta>\<^sub>1 \<rho>) (snd \<theta>\<^sub>1 \<rho>) M (tsubst \<theta>\<^sub>1 B) V\<^sub>1 r2 \<and>
       r = map_option (\<lambda>(\<theta>\<^sub>2, V\<^sub>2). (\<theta>\<^sub>1 \<circ>\<^sub>s \<theta>\<^sub>2, V\<^sub>2)) r2)"
      using Comp_fail by simp
  qed
qed

lemma sd_Id': "valid_senv \<epsilon> \<Longrightarrow> \<forall>i. valid_ty (h i) \<Longrightarrow> E = sinst_env h \<epsilon> \<Longrightarrow> \<epsilon> \<triangleright> Id : TEnv E"
  using sdtyping.Id by blast

lemma sd_Extn':
  "\<epsilon> \<triangleright> M : A \<Longrightarrow> \<epsilon> \<triangleright> N : TEnv E \<Longrightarrow> E = \<lbrace>x : C\<rbrace> H \<Longrightarrow> x |\<notin>| edom H \<Longrightarrow>
    E' = \<lbrace>x : A\<rbrace> H \<Longrightarrow> \<epsilon> \<triangleright> Extn M x N : TEnv E'"
  using sdtyping.Extn by blast

text \<open>The typing \<open>\<epsilon>\<^sub>0 \<triangleright> N\<^sub>0 : H\<^sub>0\<close> of note G21, with \<open>H\<^sub>0 = {f : \<alpha> \<rightarrow> \<alpha>}{g : \<alpha> \<rightarrow> \<alpha>}{w : \<alpha> \<rightarrow> \<alpha>}{u : \<delta>\<^sub>2}\<rho>\<close>
  (in \<open>\<triangleright>\<close>; the same derivation as in \<open>G21_printed_typing\<close>).\<close>

lemma G21_N0_typing:
  assumes vars: "distinct [w, u, f, g]" and pv: "{|w, u, f, g|} |\<subseteq>| pvar \<rho>"
  shows "smono_env (\<lbrace>w : TVar \<delta>\<^sub>1\<rbrace> \<lbrace>u : TVar \<delta>\<^sub>2\<rbrace> \<lbrace>f : TVar \<delta>\<^sub>3\<rbrace> \<lbrace>g : TVar \<delta>\<^sub>4\<rbrace> Env fmempty \<rho>) \<triangleright>
      App (Lam w (Extn (Var w) f (Extn (Var w) g Id))) (Lam u (Var u)) :
      TEnv (\<lbrace>f : TVar \<alpha> \<rightarrow> TVar \<alpha>\<rbrace> \<lbrace>g : TVar \<alpha> \<rightarrow> TVar \<alpha>\<rbrace> \<lbrace>w : TVar \<alpha> \<rightarrow> TVar \<alpha>\<rbrace> \<lbrace>u : TVar \<delta>\<^sub>2\<rbrace> Env fmempty \<rho>)"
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
  have e0: "smono_env (\<lbrace>w : TVar \<delta>\<^sub>1\<rbrace> \<lbrace>u : TVar \<delta>\<^sub>2\<rbrace> \<lbrace>f : TVar \<delta>\<^sub>3\<rbrace> \<lbrace>g : TVar \<delta>\<^sub>4\<rbrace> Env fmempty \<rho>) = ?\<epsilon>0"
    by (simp add: fmmap_fmupd)
  have vc: "valid_senv ?c" using pvs by auto
  have wA: "?c \<triangleright> Var w : ?A"
    using vc by (intro sd_Var'[where h = TVar and \<sigma> = "smono ?A"]) simp_all
  have idt: "?c \<triangleright> Id : TEnv (\<lbrace>g : TVar \<delta>\<^sub>4\<rbrace> ?H1)"
  proof (rule sd_Id'[where h = TVar])
    show "\<lbrace>g : TVar \<delta>\<^sub>4\<rbrace> ?H1 = sinst_env TVar ?c"
      by (rule env_eqI) (use neq in auto)
  qed (use vc in simp_all)
  have ext_g: "?c \<triangleright> Extn (Var w) g Id : TEnv (\<lbrace>g : ?A\<rbrace> ?H1)"
    by (rule sd_Extn'[OF wA idt refl]) (use neq in simp_all)
  have ext_f: "?c \<triangleright> Extn (Var w) f (Extn (Var w) g Id) : TEnv ?H0"
  proof (rule sd_Extn'[OF wA ext_g, where C = "TVar \<delta>\<^sub>3" and H = ?H2])
    show "\<lbrace>g : ?A\<rbrace> ?H1 = \<lbrace>f : TVar \<delta>\<^sub>3\<rbrace> ?H2" by (rule env_eqI) (use neq in auto)
    show "f |\<notin>| edom ?H2" using neq by simp
  qed simp
  have lam_w: "?\<epsilon>0 \<triangleright> Lam w (Extn (Var w) f (Extn (Var w) g Id)) : ?A \<rightarrow> TEnv ?H0"
    using ext_f by (rule sdtyping.Lam) simp
  have lam_u: "?\<epsilon>0 \<triangleright> Lam u (Var u) : ?A"
  proof -
    let ?mu = "fmupd w (SVar \<delta>\<^sub>1) (fmupd f (SVar \<delta>\<^sub>3) (fmupd g (SVar \<delta>\<^sub>4) fmempty))"
    have eq: "fmupd w (SVar \<delta>\<^sub>1) ?m = fmupd u (SVar \<delta>\<^sub>2) ?mu"
      using neq by (simp add: fmupd_reorder_neq)
    have vu: "valid_senv (SE (fmupd u (smono (TVar \<alpha>)) ?mu) \<rho>)"
      using pvs by auto
    have "SE (fmupd u (smono (TVar \<alpha>)) ?mu) \<rho> \<triangleright> Var u : TVar \<alpha>"
      using vu by (intro sd_Var'[where h = TVar and \<sigma> = "smono (TVar \<alpha>)"]) simp_all
    then have "SE (fmupd u (SVar \<delta>\<^sub>2) ?mu) \<rho> \<triangleright> Lam u (Var u) : TVar \<alpha> \<rightarrow> TVar \<alpha>"
      by (rule sdtyping.Lam) simp
    then show ?thesis by (simp only: eq)
  qed
  have "?\<epsilon>0 \<triangleright> App (Lam w (Extn (Var w) f (Extn (Var w) g Id))) (Lam u (Var u)) : TEnv ?H0"
    using lam_w lam_u by (rule sdtyping.App)
  then show ?thesis by (simp only: e0)
qed

text \<open>The shape of the result of \<open>N\<^sub>0\<close>: in every typing of \<open>N\<^sub>0\<close> in an environment monotype \<open>F\<close>,
  the bindings of \<open>f\<close>, \<open>g\<close> and \<open>w\<close> have the type \<open>A \<rightarrow> A\<close> of \<open>\<lambda>u.u\<close>.\<close>

lemma G21_N0_shape:
  assumes ty: "smono_env F \<triangleright> App (Lam w (Extn (Var w) f (Extn (Var w) g Id))) (Lam u (Var u)) : TEnv F'"
    and fg: "f \<noteq> g" and wf: "w \<noteq> f" and wg: "w \<noteq> g"
  obtains A where "F' = \<lbrace>f : A \<rightarrow> A\<rbrace> \<lbrace>g : A \<rightarrow> A\<rbrace> \<lbrace>w : A \<rightarrow> A\<rbrace> F"
proof -
  from ty obtain C where tL: "smono_env F \<triangleright> Lam w (Extn (Var w) f (Extn (Var w) g Id)) : C \<rightarrow> TEnv F'"
    and tR: "smono_env F \<triangleright> Lam u (Var u) : C"
    by (auto elim: sdtyping_AppE)
  from tR obtain m' \<rho>'' A' B' where CAB: "C = A' \<rightarrow> B'"
    and tV: "SE (fmupd u (smono A') m') \<rho>'' \<triangleright> Var u : B'"
    by (auto elim: sdtyping_LamE)
  from tV obtain \<sigma> h where lku: "fmlookup (fmupd u (smono A') m') u = Some \<sigma>" and B\<sigma>: "B' = sinst h \<sigma>"
    by (auto elim: sdtyping_SE_VarE)
  from lku have "\<sigma> = smono A'" by simp
  with B\<sigma> CAB have CA: "C = A' \<rightarrow> A'" by simp
  from tL obtain c m \<rho>' where e1: "smono_env F = SE (fmupd w c m) \<rho>'"
    and tB: "SE (fmupd w (smono C) m) \<rho>' \<triangleright> Extn (Var w) f (Extn (Var w) g Id) : TEnv F'"
    by (auto elim: sdtyping_LamE)
  obtain mF \<rho>F where F: "F = Env mF \<rho>F" by (cases F)
  from F e1 have \<rho>': "\<rho>' = \<rho>F" and mm: "fmmap smono mF = fmupd w c m" by simp_all
  have \<epsilon>1: "SE (fmupd w (smono C) m) \<rho>' = smono_env (\<lbrace>w : C\<rbrace> F)"
  proof -
    have "fmupd w (smono C) m = fmmap smono (fmupd w C mF)"
    proof (rule fmap_ext)
      fix y
      show "fmlookup (fmupd w (smono C) m) y = fmlookup (fmmap smono (fmupd w C mF)) y"
      proof (cases "y = w")
        case False
        have "fmlookup (fmmap smono mF) y = fmlookup m y" using mm False by simp
        then show ?thesis using False by simp
      qed simp
    qed
    then show ?thesis using F \<rho>' by simp
  qed
  have wC: "B = C" if "SE (fmupd w (smono C) m) \<rho>' \<triangleright> Var w : B" for B
  proof -
    from that obtain \<sigma>' h' where lk: "fmlookup (fmupd w (smono C) m) w = Some \<sigma>'"
      and B\<sigma>: "B = sinst h' \<sigma>'"
      by (auto elim: sdtyping_SE_VarE)
    from lk have "\<sigma>' = smono C" by simp
    with B\<sigma> show ?thesis by simp
  qed
  from tB obtain A\<^sub>1 C\<^sub>1 H\<^sub>1 where F'1: "F' = \<lbrace>f : A\<^sub>1\<rbrace> H\<^sub>1"
    and tw1: "SE (fmupd w (smono C) m) \<rho>' \<triangleright> Var w : A\<^sub>1"
    and t2: "SE (fmupd w (smono C) m) \<rho>' \<triangleright> Extn (Var w) g Id : TEnv (\<lbrace>f : C\<^sub>1\<rbrace> H\<^sub>1)"
    by (auto elim: sdtyping_ExtnE)
  from t2 obtain A\<^sub>2 C\<^sub>2 H\<^sub>2 where e2: "\<lbrace>f : C\<^sub>1\<rbrace> H\<^sub>1 = \<lbrace>g : A\<^sub>2\<rbrace> H\<^sub>2"
    and tw2: "SE (fmupd w (smono C) m) \<rho>' \<triangleright> Var w : A\<^sub>2"
    and t3: "SE (fmupd w (smono C) m) \<rho>' \<triangleright> Id : TEnv (\<lbrace>g : C\<^sub>2\<rbrace> H\<^sub>2)"
    by (auto elim: sdtyping_ExtnE)
  from t3 obtain h'' where e3: "\<lbrace>g : C\<^sub>2\<rbrace> H\<^sub>2 = sinst_env h'' (SE (fmupd w (smono C) m) \<rho>')"
    by (auto elim: sdtyping_IdE)
  have e3': "\<lbrace>g : C\<^sub>2\<rbrace> H\<^sub>2 = \<lbrace>w : C\<rbrace> F" using e3 by (simp only: \<epsilon>1 sinst_env_smono)
  have A1: "A\<^sub>1 = C" using tw1 by (rule wC)
  have A2: "A\<^sub>2 = C" using tw2 by (rule wC)
  have l2: "(if f = y then Some C\<^sub>1 else elookup H\<^sub>1 y) = (if g = y then Some A\<^sub>2 else elookup H\<^sub>2 y)" for y
    using arg_cong[OF e2, of "\<lambda>E. elookup E y"] by simp
  have l3: "(if g = y then Some C\<^sub>2 else elookup H\<^sub>2 y) = (if w = y then Some C else elookup F y)" for y
    using arg_cong[OF e3', of "\<lambda>E. elookup E y"] by simp
  have r2: "erow H\<^sub>1 = erow H\<^sub>2" using arg_cong[OF e2, of erow] by simp
  have r3: "erow H\<^sub>2 = erow F" using arg_cong[OF e3', of erow] by simp
  have "F' = \<lbrace>f : C\<rbrace> \<lbrace>g : C\<rbrace> \<lbrace>w : C\<rbrace> F"
  proof (rule env_eqI)
    show "erow F' = erow (\<lbrace>f : C\<rbrace> \<lbrace>g : C\<rbrace> \<lbrace>w : C\<rbrace> F)" using F'1 r2 r3 by simp
    fix y
    show "elookup F' y = elookup (\<lbrace>f : C\<rbrace> \<lbrace>g : C\<rbrace> \<lbrace>w : C\<rbrace> F) y"
      using F'1 l2[of y] l3[of y] A1 A2 fg wf wg by (auto split: if_splits)
  qed
  with CA show ?thesis by (intro that[of A']) simp
qed

lemma ftv_env_G21_ctx:
  "ftv_env (\<lbrace>w : TVar \<delta>\<^sub>1\<rbrace> \<lbrace>u : TVar \<delta>\<^sub>2\<rbrace> \<lbrace>f : TVar \<delta>\<^sub>3\<rbrace> \<lbrace>g : TVar \<delta>\<^sub>4\<rbrace> Env fmempty \<rho>) \<subseteq>
     {Inl \<delta>\<^sub>1, Inl \<delta>\<^sub>2, Inl \<delta>\<^sub>3, Inl \<delta>\<^sub>4, Inr \<rho>}"
  by (auto simp: ftv_env_iff simp del: ftv_env.simps split: if_splits)

text \<open>The two calls of the case \<open>M \<circ> N\<close> on \<open>M\<^sub>0\<close> in the context \<open>\<epsilon>\<^sub>0\<close>, with the printed quantified
  set: every run of the first call succeeds, and then the second call satisfies the
  assumptions of Definition 25 and every run of it succeeds (Theorem 9 for the terms \<open>N\<^sub>0\<close> and
  \<open>f g\<close>, which have no environment composition).\<close>

lemma G21_calls:
  fixes w u f g :: var and \<delta>\<^sub>1 \<delta>\<^sub>2 \<delta>\<^sub>3 \<delta>\<^sub>4 \<alpha> :: tvar and \<rho> :: evar
  defines "E\<^sub>0 \<equiv> \<lbrace>w : TVar \<delta>\<^sub>1\<rbrace> \<lbrace>u : TVar \<delta>\<^sub>2\<rbrace> \<lbrace>f : TVar \<delta>\<^sub>3\<rbrace> \<lbrace>g : TVar \<delta>\<^sub>4\<rbrace> Env fmempty \<rho>"
    and "N\<^sub>0 \<equiv> App (Lam w (Extn (Var w) f (Extn (Var w) g Id))) (Lam u (Var u))"
  assumes vars: "distinct [w, u, f, g]" and pv: "{|w, u, f, g|} |\<subseteq>| pvar \<rho>"
    and V: "{Inl \<delta>\<^sub>1, Inl \<delta>\<^sub>2, Inl \<delta>\<^sub>3, Inl \<delta>\<^sub>4, Inr \<rho>, Inl \<alpha>} \<subseteq> fset V"
    and \<alpha>\<delta>: "\<alpha> \<notin> {\<delta>\<^sub>1, \<delta>\<^sub>2, \<delta>\<^sub>3, \<delta>\<^sub>4}"
    and \<rho>\<^sub>1: "Inr \<rho>\<^sub>1 |\<notin>| V" and p\<rho>\<^sub>1: "pvar \<rho>\<^sub>1 = {||}"
    and r1: "infer {||} E\<^sub>0 N\<^sub>0 (TEnv (Env fmempty \<rho>\<^sub>1)) (finsert (Inr \<rho>\<^sub>1) V) r1"
  shows "\<exists>\<theta>\<^sub>1 V\<^sub>1. r1 = Some (\<theta>\<^sub>1, V\<^sub>1) \<and>
    infer_inv (comp_qvars_printed {||} E\<^sub>0 \<theta>\<^sub>1 \<rho>\<^sub>1) (snd \<theta>\<^sub>1 \<rho>\<^sub>1) (tsubst \<theta>\<^sub>1 (TVar \<alpha>)) V\<^sub>1 \<and>
    (\<forall>r2. infer (comp_qvars_printed {||} E\<^sub>0 \<theta>\<^sub>1 \<rho>\<^sub>1) (snd \<theta>\<^sub>1 \<rho>\<^sub>1) (App (Var f) (Var g))
       (tsubst \<theta>\<^sub>1 (TVar \<alpha>)) V\<^sub>1 r2 \<longrightarrow> (\<exists>\<theta>\<^sub>2 V\<^sub>2. r2 = Some (\<theta>\<^sub>2, V\<^sub>2)))"
proof -
  have neq: "w \<noteq> u" "w \<noteq> f" "w \<noteq> g" "u \<noteq> f" "u \<noteq> g" "f \<noteq> g"
    "u \<noteq> w" "f \<noteq> w" "g \<noteq> w" "f \<noteq> u" "g \<noteq> u" "g \<noteq> f"
    using vars by auto
  have pvs: "w |\<in>| pvar \<rho>" "u |\<in>| pvar \<rho>" "f |\<in>| pvar \<rho>" "g |\<in>| pvar \<rho>" using pv by auto
  have fE: "ftv_env E\<^sub>0 \<subseteq> {Inl \<delta>\<^sub>1, Inl \<delta>\<^sub>2, Inl \<delta>\<^sub>3, Inl \<delta>\<^sub>4, Inr \<rho>}"
    unfolding E\<^sub>0_def by (rule ftv_env_G21_ctx)
  have vE: "valid_env E\<^sub>0" unfolding E\<^sub>0_def using neq pvs by simp
  have inv: "infer_inv {||} E\<^sub>0 (TVar \<alpha>) V" using vE fE V by (auto simp: infer_inv_def)
  have inv1: "infer_inv {||} E\<^sub>0 (TEnv (Env fmempty \<rho>\<^sub>1)) (finsert (Inr \<rho>\<^sub>1) V)"
    using inv \<rho>\<^sub>1 p\<rho>\<^sub>1 by (rule Comp_inv(1))
  let ?\<beta>\<^sub>0 = "Suc (\<delta>\<^sub>1 + \<delta>\<^sub>2 + \<delta>\<^sub>3 + \<delta>\<^sub>4)"
  have \<beta>\<^sub>0: "?\<beta>\<^sub>0 \<noteq> \<delta>\<^sub>1" "?\<beta>\<^sub>0 \<noteq> \<delta>\<^sub>2" "?\<beta>\<^sub>0 \<noteq> \<delta>\<^sub>3" "?\<beta>\<^sub>0 \<noteq> \<delta>\<^sub>4" by simp_all
  let ?B = "TVar ?\<beta>\<^sub>0 \<rightarrow> TVar ?\<beta>\<^sub>0"
  let ?H = "\<lbrace>f : ?B\<rbrace> \<lbrace>g : ?B\<rbrace> \<lbrace>w : ?B\<rbrace> \<lbrace>u : TVar \<delta>\<^sub>2\<rbrace> Env fmempty \<rho>"
  let ?\<tau> = "(fst id_subst, (snd id_subst)(\<rho>\<^sub>1 := ?H))"
  have vH: "valid_env ?H" using neq pvs by simp
  have v\<tau>: "valid_subst ?\<tau>" by (rule valid_subst_snd_upd[OF valid_id_subst vH]) (use p\<rho>\<^sub>1 in simp_all)
  have As\<tau>: "\<forall>a \<in> fset {||}. Inl a \<notin> svar ?\<tau>" by simp
  have \<rho>\<^sub>1E: "Inr \<rho>\<^sub>1 \<notin> ftv_env E\<^sub>0" using fE V \<rho>\<^sub>1 by auto
  have e\<tau>E: "esubst ?\<tau> E\<^sub>0 = E\<^sub>0"
  proof -
    have "esubst ?\<tau> E\<^sub>0 = esubst id_subst E\<^sub>0"
    proof (rule sagree_esubst, intro ballI)
      fix v
      assume "v \<in> ftv_env E\<^sub>0"
      then have "v \<noteq> Inr \<rho>\<^sub>1" using \<rho>\<^sub>1E by blast
      then show "vimg ?\<tau> v = vimg id_subst v" by (cases v) auto
    qed
    then show ?thesis by simp
  qed
  have ty1: "sforall_set {||} (esubst ?\<tau> E\<^sub>0) \<triangleright> N\<^sub>0 : tsubst ?\<tau> (TEnv (Env fmempty \<rho>\<^sub>1))"
  proof -
    have "smono_env E\<^sub>0 \<triangleright> N\<^sub>0 : TEnv ?H" unfolding E\<^sub>0_def N\<^sub>0_def using vars pv by (rule G21_N0_typing)
    moreover have "tsubst ?\<tau> (TEnv (Env fmempty \<rho>\<^sub>1)) = TEnv ?H" by (simp add: id_subst_def)
    ultimately show ?thesis by (simp only: e\<tau>E sforall_set_empty)
  qed
  have cfN: "comp_free N\<^sub>0" unfolding N\<^sub>0_def by simp
  obtain \<theta>\<^sub>1 V\<^sub>1 \<mu>\<^sub>1 where r1S: "r1 = Some (\<theta>\<^sub>1, V\<^sub>1)" and v\<mu>1: "valid_subst \<mu>\<^sub>1"
    and m1: "\<forall>v \<in> (ftv_env E\<^sub>0 - Inl ` fset {||}) \<union> ftv (TEnv (Env fmempty \<rho>\<^sub>1)).
      vimg ?\<tau> v = tsubst \<mu>\<^sub>1 (vimg \<theta>\<^sub>1 v)"
    by (rule complete_forD[OF complete_comp_free[OF cfN] inv1 v\<tau> As\<tau> ty1 r1])
  have res1: "infer_res {||} E\<^sub>0 (TEnv (Env fmempty \<rho>\<^sub>1)) (finsert (Inr \<rho>\<^sub>1) V) \<theta>\<^sub>1 V\<^sub>1"
    using r1[unfolded r1S] inv1 refl by (rule infer_res_Some)
  have v\<theta>1: "valid_subst \<theta>\<^sub>1" and VV1: "fset (finsert (Inr \<rho>\<^sub>1) V) \<subseteq> fset V\<^sub>1"
    and s1V: "svar \<theta>\<^sub>1 \<subseteq> fset V\<^sub>1"
    and s1X: "svar \<theta>\<^sub>1 \<subseteq> (ftv_env E\<^sub>0 - Inl ` fset {||}) \<union> ftv (TEnv (Env fmempty \<rho>\<^sub>1)) \<union>
      (fset V\<^sub>1 - fset (finsert (Inr \<rho>\<^sub>1) V))"
    using res1 unfolding infer_res_def res_on_def by blast+
  have \<alpha>\<theta>1: "Inl \<alpha> \<notin> svar \<theta>\<^sub>1"
  proof -
    have "Inl \<alpha> \<notin> ftv_env E\<^sub>0" using fE \<alpha>\<delta> by auto
    then have "Inl \<alpha> \<notin> (ftv_env E\<^sub>0 - Inl ` fset {||}) \<union> ftv (TEnv (Env fmempty \<rho>\<^sub>1))" by simp
    moreover have "Inl \<alpha> \<in> fset (finsert (Inr \<rho>\<^sub>1) V)" using V by simp
    ultimately show ?thesis using s1X by blast
  qed
  have sound: "smono_env (esubst \<theta>\<^sub>1 E\<^sub>0) \<triangleright> N\<^sub>0 : TEnv (snd \<theta>\<^sub>1 \<rho>\<^sub>1)"
    using Theorem_7[OF r1[unfolded r1S] inv1]
    by (simp only: sforall_set_empty ssubst_env_smono tsubst_TEnv esubst_var)
  obtain A where sh: "snd \<theta>\<^sub>1 \<rho>\<^sub>1 = \<lbrace>f : A \<rightarrow> A\<rbrace> \<lbrace>g : A \<rightarrow> A\<rbrace> \<lbrace>w : A \<rightarrow> A\<rbrace> esubst \<theta>\<^sub>1 E\<^sub>0"
    using sound[unfolded N\<^sub>0_def] neq(6) neq(2) neq(3) by (rule G21_N0_shape)
  have eH: "esubst \<mu>\<^sub>1 (snd \<theta>\<^sub>1 \<rho>\<^sub>1) = ?H"
  proof -
    have "Inr \<rho>\<^sub>1 \<in> (ftv_env E\<^sub>0 - Inl ` fset {||}) \<union> ftv (TEnv (Env fmempty \<rho>\<^sub>1))" by simp
    with m1 have "vimg ?\<tau> (Inr \<rho>\<^sub>1) = tsubst \<mu>\<^sub>1 (vimg \<theta>\<^sub>1 (Inr \<rho>\<^sub>1))" by blast
    then show ?thesis by (simp add: id_subst_def)
  qed
  have eE: "esubst \<mu>\<^sub>1 (esubst \<theta>\<^sub>1 E\<^sub>0) = E\<^sub>0"
  proof -
    have "esubst \<mu>\<^sub>1 (esubst \<theta>\<^sub>1 E\<^sub>0) = esubst (\<theta>\<^sub>1 \<circ>\<^sub>s \<mu>\<^sub>1) E\<^sub>0" by (simp add: esubst_scomp)
    also have "\<dots> = esubst ?\<tau> E\<^sub>0"
    proof (rule sagree_esubst, intro ballI)
      fix v
      assume "v \<in> ftv_env E\<^sub>0"
      then have "v \<in> (ftv_env E\<^sub>0 - Inl ` fset {||}) \<union> ftv (TEnv (Env fmempty \<rho>\<^sub>1))" by simp
      with m1 have "vimg ?\<tau> v = tsubst \<mu>\<^sub>1 (vimg \<theta>\<^sub>1 v)" by blast
      then show "vimg (\<theta>\<^sub>1 \<circ>\<^sub>s \<mu>\<^sub>1) v = vimg ?\<tau> v" by (simp only: vimg_scomp)
    qed
    also have "\<dots> = E\<^sub>0" by (rule e\<tau>E)
    finally show ?thesis .
  qed
  have vF: "valid_env (esubst \<theta>\<^sub>1 E\<^sub>0)" using v\<theta>1 vE by (rule valid_esubst)
  have vF1: "valid_env (snd \<theta>\<^sub>1 \<rho>\<^sub>1)" using v\<theta>1 by (rule valid_substD(2))
  have lkf: "elookup (snd \<theta>\<^sub>1 \<rho>\<^sub>1) f = Some (A \<rightarrow> A)" using sh by simp
  have "elookup (esubst \<mu>\<^sub>1 (snd \<theta>\<^sub>1 \<rho>\<^sub>1)) f = Some (tsubst \<mu>\<^sub>1 (A \<rightarrow> A))"
    using v\<mu>1 vF1 lkf by (rule elookup_esubst_valid)
  then have tA: "tsubst \<mu>\<^sub>1 A = TVar ?\<beta>\<^sub>0" using eH by simp
  obtain \<beta> where A\<beta>: "A = TVar \<beta>" and \<mu>\<beta>: "fst \<mu>\<^sub>1 \<beta> = TVar ?\<beta>\<^sub>0"
  proof (cases A)
    case (TVar b)
    with tA show ?thesis by (intro that[of b]) simp_all
  next
    case (TEnv E')
    with tA show ?thesis by simp
  next
    case (TFun A1 A2)
    with tA show ?thesis by simp
  qed
  have \<beta>F: "Inl \<beta> \<notin> ftv_env (esubst \<theta>\<^sub>1 E\<^sub>0)"
  proof
    assume "Inl \<beta> \<in> ftv_env (esubst \<theta>\<^sub>1 E\<^sub>0)"
    with v\<mu>1 vF have sub: "ftv (vimg \<mu>\<^sub>1 (Inl \<beta>)) \<subseteq> ftv_env (esubst \<mu>\<^sub>1 (esubst \<theta>\<^sub>1 E\<^sub>0))"
      by (rule ftv_vimg_esubst)
    have "ftv (vimg \<mu>\<^sub>1 (Inl \<beta>)) = {Inl ?\<beta>\<^sub>0}" using \<mu>\<beta> by simp
    with sub eE have "Inl ?\<beta>\<^sub>0 \<in> ftv_env E\<^sub>0" by simp
    with fE \<beta>\<^sub>0 show False by auto
  qed
  define Bs where "Bs = comp_qvars_printed {||} E\<^sub>0 \<theta>\<^sub>1 \<rho>\<^sub>1"
  have fBs: "fset Bs = {b. Inl b \<in> ftv_env (snd \<theta>\<^sub>1 \<rho>\<^sub>1)} - ({b. Inl b \<in> ftv_env (esubst \<theta>\<^sub>1 E\<^sub>0)} - fset {||})"
    unfolding Bs_def by (rule fset_comp_qvars_printed)
  have \<beta>Bs: "\<beta> \<in> fset Bs"
  proof -
    have "ftv (A \<rightarrow> A) \<subseteq> ftv_env (snd \<theta>\<^sub>1 \<rho>\<^sub>1)" using lkf by (rule ftv_elookup_subset)
    then have "Inl \<beta> \<in> ftv_env (snd \<theta>\<^sub>1 \<rho>\<^sub>1)" using A\<beta> by simp
    with \<beta>F fBs show ?thesis by simp
  qed
  have fF1: "ftv_env (snd \<theta>\<^sub>1 \<rho>\<^sub>1) \<subseteq> fset V\<^sub>1"
  proof -
    have "ftv_env (snd \<theta>\<^sub>1 \<rho>\<^sub>1) \<subseteq> insert (Inr \<rho>\<^sub>1) (svar \<theta>\<^sub>1)" by (rule ftv_snd_svar)
    moreover have "Inr \<rho>\<^sub>1 \<in> fset V\<^sub>1" using VV1 by auto
    ultimately show ?thesis using s1V by blast
  qed
  have \<alpha>F1: "Inl \<alpha> \<notin> ftv_env (snd \<theta>\<^sub>1 \<rho>\<^sub>1)"
  proof -
    have "ftv_env (snd \<theta>\<^sub>1 \<rho>\<^sub>1) \<subseteq> insert (Inr \<rho>\<^sub>1) (svar \<theta>\<^sub>1)" by (rule ftv_snd_svar)
    then show ?thesis using \<alpha>\<theta>1 by blast
  qed
  have \<alpha>Bs: "\<alpha> \<notin> fset Bs" using fBs \<alpha>F1 by simp
  have t\<alpha>: "tsubst \<theta>\<^sub>1 (TVar \<alpha>) = TVar \<alpha>"
  proof -
    have "Inl \<alpha> \<notin> sdom \<theta>\<^sub>1" using \<alpha>\<theta>1 sdom_subset_svar by blast
    then show ?thesis by (simp add: in_sdom_vimg)
  qed
  have inv2: "infer_inv Bs (snd \<theta>\<^sub>1 \<rho>\<^sub>1) (tsubst \<theta>\<^sub>1 (TVar \<alpha>)) V\<^sub>1"
    unfolding infer_inv_def t\<alpha>
  proof (intro conjI)
    show "valid_env (snd \<theta>\<^sub>1 \<rho>\<^sub>1)" by (rule vF1)
    show "valid_ty (TVar \<alpha>)" by simp
    show "Inl ` fset Bs \<subseteq> fset V\<^sub>1" using fBs fF1 by auto
    show "ftv_env (snd \<theta>\<^sub>1 \<rho>\<^sub>1) \<subseteq> fset V\<^sub>1" by (rule fF1)
    show "ftv (TVar \<alpha>) \<subseteq> fset V\<^sub>1" using V VV1 by auto
    show "\<forall>a \<in> fset Bs. Inl a \<notin> ftv (TVar \<alpha>)" using \<alpha>Bs by auto
  qed
  let ?\<tau>2 = "((fst id_subst)(\<alpha> := TVar \<alpha> \<rightarrow> TVar \<alpha>), snd id_subst)"
  have v2: "valid_subst ?\<tau>2" by (rule valid_subst_fst[where S = "{\<alpha>}", OF valid_id_subst]) simp_all
  have s2: "svar ?\<tau>2 \<subseteq> {Inl \<alpha>}"
  proof -
    have "svar ?\<tau>2 \<subseteq> svar id_subst \<union> Inl ` {\<alpha>} \<union>
        (\<Union>b \<in> {\<alpha>}. ftv (((fst id_subst)(\<alpha> := TVar \<alpha> \<rightarrow> TVar \<alpha>)) b))"
      by (rule svar_fst_upd) simp
    moreover have "svar id_subst = {}" by (simp add: svar_def sdom_def id_subst_def)
    ultimately show ?thesis by auto
  qed
  have As2: "\<forall>b \<in> fset Bs. Inl b \<notin> svar ?\<tau>2" using s2 \<alpha>Bs by auto
  have eF1: "esubst ?\<tau>2 (snd \<theta>\<^sub>1 \<rho>\<^sub>1) = snd \<theta>\<^sub>1 \<rho>\<^sub>1"
  proof -
    have "esubst ?\<tau>2 (snd \<theta>\<^sub>1 \<rho>\<^sub>1) = esubst id_subst (snd \<theta>\<^sub>1 \<rho>\<^sub>1)"
    proof (rule sagree_esubst, intro ballI)
      fix v
      assume "v \<in> ftv_env (snd \<theta>\<^sub>1 \<rho>\<^sub>1)"
      then have "v \<noteq> Inl \<alpha>" using \<alpha>F1 by blast
      then show "vimg ?\<tau>2 v = vimg id_subst v" by (cases v) auto
    qed
    then show ?thesis by simp
  qed
  have t\<alpha>2: "tsubst ?\<tau>2 (TVar \<alpha>) = TVar \<alpha> \<rightarrow> TVar \<alpha>" by simp
  have ty2: "sforall_set Bs (esubst ?\<tau>2 (snd \<theta>\<^sub>1 \<rho>\<^sub>1)) \<triangleright> App (Var f) (Var g) : tsubst ?\<tau>2 (tsubst \<theta>\<^sub>1 (TVar \<alpha>))"
  proof -
    let ?G = "esubst \<theta>\<^sub>1 E\<^sub>0"
    let ?\<sigma> = "sclose_map (\<lambda>\<alpha>. if \<alpha> |\<in>| Bs then Some \<alpha> else None) (smono (TVar \<beta> \<rightarrow> TVar \<beta>))"
    obtain m\<^sub>0 \<rho>' where e0: "sforall_set Bs ?G = SE m\<^sub>0 \<rho>'" by (cases "sforall_set Bs ?G")
    have e1: "sforall_set Bs (\<lbrace>w : TVar \<beta> \<rightarrow> TVar \<beta>\<rbrace> ?G) = SE (fmupd w ?\<sigma> m\<^sub>0) \<rho>'"
      using e0 by (rule sforall_set_ext)
    have e2: "sforall_set Bs (\<lbrace>g : TVar \<beta> \<rightarrow> TVar \<beta>\<rbrace> \<lbrace>w : TVar \<beta> \<rightarrow> TVar \<beta>\<rbrace> ?G) =
        SE (fmupd g ?\<sigma> (fmupd w ?\<sigma> m\<^sub>0)) \<rho>'"
      using e1 by (rule sforall_set_ext)
    have eS: "sforall_set Bs (snd \<theta>\<^sub>1 \<rho>\<^sub>1) = SE (fmupd f ?\<sigma> (fmupd g ?\<sigma> (fmupd w ?\<sigma> m\<^sub>0))) \<rho>'"
      unfolding sh A\<beta> using e2 by (rule sforall_set_ext)
    have \<sigma>: "?\<sigma> = SFun (SBnd \<beta>) (SBnd \<beta>)" using \<beta>Bs by simp
    let ?m = "fmupd f ?\<sigma> (fmupd g ?\<sigma> (fmupd w ?\<sigma> m\<^sub>0))"
    have vS: "valid_senv (SE ?m \<rho>')"
    proof -
      have "valid_senv (sforall_set Bs (snd \<theta>\<^sub>1 \<rho>\<^sub>1))" using vF1 by simp
      then show ?thesis by (simp only: eS)
    qed
    have t1: "SE ?m \<rho>' \<triangleright> Var f : sinst (\<lambda>_. TVar \<alpha> \<rightarrow> TVar \<alpha>) ?\<sigma>"
      by (rule sdtyping.Var) (use vS in simp_all)
    have t2: "SE ?m \<rho>' \<triangleright> Var g : sinst (\<lambda>_. TVar \<alpha>) ?\<sigma>"
      by (rule sdtyping.Var) (use vS neq in simp_all)
    have t1': "SE ?m \<rho>' \<triangleright> Var f : (TVar \<alpha> \<rightarrow> TVar \<alpha>) \<rightarrow> (TVar \<alpha> \<rightarrow> TVar \<alpha>)"
      using t1 by (simp only: \<sigma> sinst.simps)
    have t2': "SE ?m \<rho>' \<triangleright> Var g : TVar \<alpha> \<rightarrow> TVar \<alpha>"
      using t2 by (simp only: \<sigma> sinst.simps)
    have "SE ?m \<rho>' \<triangleright> App (Var f) (Var g) : TVar \<alpha> \<rightarrow> TVar \<alpha>"
      using t1' t2' by (rule sdtyping.App)
    then show ?thesis by (simp only: eF1 t\<alpha> t\<alpha>2 eS)
  qed
  have cfM: "comp_free (App (Var f) (Var g))" by simp
  have all2: "\<forall>r2. infer Bs (snd \<theta>\<^sub>1 \<rho>\<^sub>1) (App (Var f) (Var g)) (tsubst \<theta>\<^sub>1 (TVar \<alpha>)) V\<^sub>1 r2 \<longrightarrow>
      (\<exists>\<theta>\<^sub>2 V\<^sub>2. r2 = Some (\<theta>\<^sub>2, V\<^sub>2))"
  proof (intro allI impI)
    fix r2
    assume r2: "infer Bs (snd \<theta>\<^sub>1 \<rho>\<^sub>1) (App (Var f) (Var g)) (tsubst \<theta>\<^sub>1 (TVar \<alpha>)) V\<^sub>1 r2"
    obtain \<theta>\<^sub>2 V\<^sub>2 \<mu>\<^sub>2 where "r2 = Some (\<theta>\<^sub>2, V\<^sub>2)" and "valid_subst \<mu>\<^sub>2"
      and "\<forall>v \<in> (ftv_env (snd \<theta>\<^sub>1 \<rho>\<^sub>1) - Inl ` fset Bs) \<union> ftv (tsubst \<theta>\<^sub>1 (TVar \<alpha>)).
        vimg ?\<tau>2 v = tsubst \<mu>\<^sub>2 (vimg \<theta>\<^sub>2 v)"
      by (rule complete_forD[OF complete_comp_free[OF cfM] inv2 v2 As2 ty2 r2])
    then show "\<exists>\<theta>\<^sub>2 V\<^sub>2. r2 = Some (\<theta>\<^sub>2, V\<^sub>2)" by blast
  qed
  from r1S inv2[unfolded Bs_def] all2[unfolded Bs_def] show ?thesis by blast
qed

text \<open>The claim of note G21: the printed infer succeeds on \<open>M\<^sub>0\<close> (there is a run, and every run
  succeeds), and infer fails on it.\<close>

theorem G21_infer:
  fixes w u f g :: var and \<delta>\<^sub>1 \<delta>\<^sub>2 \<delta>\<^sub>3 \<delta>\<^sub>4 \<alpha> :: tvar and \<rho> :: evar
  defines "E\<^sub>0 \<equiv> \<lbrace>w : TVar \<delta>\<^sub>1\<rbrace> \<lbrace>u : TVar \<delta>\<^sub>2\<rbrace> \<lbrace>f : TVar \<delta>\<^sub>3\<rbrace> \<lbrace>g : TVar \<delta>\<^sub>4\<rbrace> Env fmempty \<rho>"
    and "M\<^sub>0 \<equiv> Comp (App (Var f) (Var g)) (App (Lam w (Extn (Var w) f (Extn (Var w) g Id))) (Lam u (Var u)))"
  assumes vars: "distinct [w, u, f, g]" and pv: "{|w, u, f, g|} |\<subseteq>| pvar \<rho>"
    and V: "{Inl \<delta>\<^sub>1, Inl \<delta>\<^sub>2, Inl \<delta>\<^sub>3, Inl \<delta>\<^sub>4, Inr \<rho>, Inl \<alpha>} \<subseteq> fset V"
    and \<alpha>\<delta>: "\<alpha> \<notin> {\<delta>\<^sub>1, \<delta>\<^sub>2, \<delta>\<^sub>3, \<delta>\<^sub>4}"
  shows "\<exists>r. infer_printed {||} E\<^sub>0 M\<^sub>0 (TVar \<alpha>) V r"
    and "infer_printed {||} E\<^sub>0 M\<^sub>0 (TVar \<alpha>) V r \<Longrightarrow> \<exists>\<theta> V'. r = Some (\<theta>, V')"
    and "infer {||} E\<^sub>0 M\<^sub>0 (TVar \<alpha>) V r \<Longrightarrow> r = None"
proof -
  let ?N0 = "App (Lam w (Extn (Var w) f (Extn (Var w) g Id))) (Lam u (Var u))"
  let ?M = "App (Var f) (Var g)"
  have neq: "w \<noteq> u" "w \<noteq> f" "w \<noteq> g" "u \<noteq> f" "u \<noteq> g" "f \<noteq> g"
    "u \<noteq> w" "f \<noteq> w" "g \<noteq> w" "f \<noteq> u" "g \<noteq> u" "g \<noteq> f"
    using vars by auto
  have pvs: "w |\<in>| pvar \<rho>" "u |\<in>| pvar \<rho>" "f |\<in>| pvar \<rho>" "g |\<in>| pvar \<rho>" using pv by auto
  have fE: "ftv_env E\<^sub>0 \<subseteq> {Inl \<delta>\<^sub>1, Inl \<delta>\<^sub>2, Inl \<delta>\<^sub>3, Inl \<delta>\<^sub>4, Inr \<rho>}"
    unfolding E\<^sub>0_def by (rule ftv_env_G21_ctx)
  have vE: "valid_env E\<^sub>0" unfolding E\<^sub>0_def using neq pvs by simp
  have inv: "infer_inv {||} E\<^sub>0 (TVar \<alpha>) V" using vE fE V by (auto simp: infer_inv_def)
  note calls = G21_calls[OF vars pv V \<alpha>\<delta>, folded E\<^sub>0_def]
  have cfN: "comp_free ?N0" and cfM: "comp_free ?M" by simp_all
  show "\<exists>r. infer_printed {||} E\<^sub>0 M\<^sub>0 (TVar \<alpha>) V r"
  proof -
    obtain \<rho>\<^sub>1 where \<rho>\<^sub>1: "Inr \<rho>\<^sub>1 |\<notin>| V" "pvar \<rho>\<^sub>1 = {||}" using fresh_evar by blast
    have inv1: "infer_inv {||} E\<^sub>0 (TEnv (Env fmempty \<rho>\<^sub>1)) (finsert (Inr \<rho>\<^sub>1) V)"
      using inv \<rho>\<^sub>1 by (rule Comp_inv(1))
    obtain r1 where r1: "infer {||} E\<^sub>0 ?N0 (TEnv (Env fmempty \<rho>\<^sub>1)) (finsert (Inr \<rho>\<^sub>1) V) r1"
      using Theorem_6[OF inv1] by blast
    obtain \<theta>\<^sub>1 V\<^sub>1 where r1S: "r1 = Some (\<theta>\<^sub>1, V\<^sub>1)"
      and inv2: "infer_inv (comp_qvars_printed {||} E\<^sub>0 \<theta>\<^sub>1 \<rho>\<^sub>1) (snd \<theta>\<^sub>1 \<rho>\<^sub>1) (tsubst \<theta>\<^sub>1 (TVar \<alpha>)) V\<^sub>1"
      using calls[OF \<rho>\<^sub>1 r1] by blast
    obtain r2 where r2: "infer (comp_qvars_printed {||} E\<^sub>0 \<theta>\<^sub>1 \<rho>\<^sub>1) (snd \<theta>\<^sub>1 \<rho>\<^sub>1) ?M (tsubst \<theta>\<^sub>1 (TVar \<alpha>)) V\<^sub>1 r2"
      using Theorem_6[OF inv2] by blast
    have p1: "infer_printed {||} E\<^sub>0 ?N0 (TEnv (Env fmempty \<rho>\<^sub>1)) (finsert (Inr \<rho>\<^sub>1) V) (Some (\<theta>\<^sub>1, V\<^sub>1))"
      using r1[unfolded r1S] by (simp only: infer_printed_comp_free[OF cfN])
    have p2: "infer_printed (comp_qvars_printed {||} E\<^sub>0 \<theta>\<^sub>1 \<rho>\<^sub>1) (snd \<theta>\<^sub>1 \<rho>\<^sub>1) ?M (tsubst \<theta>\<^sub>1 (TVar \<alpha>)) V\<^sub>1 r2"
      using r2 by (simp only: infer_printed_comp_free[OF cfM])
    have "infer_printed {||} E\<^sub>0 (Comp ?M ?N0) (TVar \<alpha>) V (map_option (\<lambda>(\<theta>\<^sub>2, V\<^sub>2). (\<theta>\<^sub>1 \<circ>\<^sub>s \<theta>\<^sub>2, V\<^sub>2)) r2)"
      using \<rho>\<^sub>1 p1 p2 by (rule infer_printed.Comp)
    then show ?thesis unfolding M\<^sub>0_def by blast
  qed
  show "\<exists>\<theta> V'. r = Some (\<theta>, V')" if run: "infer_printed {||} E\<^sub>0 M\<^sub>0 (TVar \<alpha>) V r"
  proof -
    from run[unfolded M\<^sub>0_def] obtain \<rho>\<^sub>1 r1 where \<rho>\<^sub>1: "Inr \<rho>\<^sub>1 |\<notin>| V" "pvar \<rho>\<^sub>1 = {||}"
      and p1: "infer_printed {||} E\<^sub>0 ?N0 (TEnv (Env fmempty \<rho>\<^sub>1)) (finsert (Inr \<rho>\<^sub>1) V) r1"
      and c1: "case r1 of None \<Rightarrow> r = None | Some (\<theta>\<^sub>1, V\<^sub>1) \<Rightarrow> (\<exists>r2.
         infer_printed (comp_qvars_printed {||} E\<^sub>0 \<theta>\<^sub>1 \<rho>\<^sub>1) (snd \<theta>\<^sub>1 \<rho>\<^sub>1) ?M (tsubst \<theta>\<^sub>1 (TVar \<alpha>)) V\<^sub>1 r2 \<and>
         r = map_option (\<lambda>(\<theta>\<^sub>2, V\<^sub>2). (\<theta>\<^sub>1 \<circ>\<^sub>s \<theta>\<^sub>2, V\<^sub>2)) r2)"
      by (rule infer_printed_CompE_gen)
    have r1: "infer {||} E\<^sub>0 ?N0 (TEnv (Env fmempty \<rho>\<^sub>1)) (finsert (Inr \<rho>\<^sub>1) V) r1"
      using p1 by (simp only: infer_printed_comp_free[OF cfN])
    obtain \<theta>\<^sub>1 V\<^sub>1 where r1S: "r1 = Some (\<theta>\<^sub>1, V\<^sub>1)"
      and all2: "\<forall>r2. infer (comp_qvars_printed {||} E\<^sub>0 \<theta>\<^sub>1 \<rho>\<^sub>1) (snd \<theta>\<^sub>1 \<rho>\<^sub>1) ?M (tsubst \<theta>\<^sub>1 (TVar \<alpha>)) V\<^sub>1 r2 \<longrightarrow>
        (\<exists>\<theta>\<^sub>2 V\<^sub>2. r2 = Some (\<theta>\<^sub>2, V\<^sub>2))"
      using calls[OF \<rho>\<^sub>1 r1] by blast
    have "\<exists>r2. infer_printed (comp_qvars_printed {||} E\<^sub>0 \<theta>\<^sub>1 \<rho>\<^sub>1) (snd \<theta>\<^sub>1 \<rho>\<^sub>1) ?M (tsubst \<theta>\<^sub>1 (TVar \<alpha>)) V\<^sub>1 r2 \<and>
        r = map_option (\<lambda>(\<theta>\<^sub>2, V\<^sub>2). (\<theta>\<^sub>1 \<circ>\<^sub>s \<theta>\<^sub>2, V\<^sub>2)) r2"
      using c1[unfolded r1S] by (simp only: option.case prod.case)
    then obtain r2 where p2: "infer_printed (comp_qvars_printed {||} E\<^sub>0 \<theta>\<^sub>1 \<rho>\<^sub>1) (snd \<theta>\<^sub>1 \<rho>\<^sub>1) ?M
        (tsubst \<theta>\<^sub>1 (TVar \<alpha>)) V\<^sub>1 r2"
      and rr: "r = map_option (\<lambda>(\<theta>\<^sub>2, V\<^sub>2). (\<theta>\<^sub>1 \<circ>\<^sub>s \<theta>\<^sub>2, V\<^sub>2)) r2" by blast
    have "infer (comp_qvars_printed {||} E\<^sub>0 \<theta>\<^sub>1 \<rho>\<^sub>1) (snd \<theta>\<^sub>1 \<rho>\<^sub>1) ?M (tsubst \<theta>\<^sub>1 (TVar \<alpha>)) V\<^sub>1 r2"
      using p2 by (simp only: infer_printed_comp_free[OF cfM])
    with all2 obtain \<theta>\<^sub>2 V\<^sub>2 where "r2 = Some (\<theta>\<^sub>2, V\<^sub>2)" by blast
    with rr show ?thesis by simp
  qed
  show "r = None" if run: "infer {||} E\<^sub>0 M\<^sub>0 (TVar \<alpha>) V r"
  proof (cases r)
    case (Some p)
    obtain \<theta> V' where p: "p = (\<theta>, V')" by (cases p)
    have T8: "dist (ssubst_env \<theta> (sforall_set {||} E\<^sub>0)) \<turnstile> M\<^sub>0 : ug (smono (tsubst \<theta> (TVar \<alpha>)))"
      using run[unfolded Some p] inv by (rule Theorem_8)
    have "\<not> dist (ssubst_env \<theta> (sforall_set {||} E\<^sub>0)) \<turnstile> M\<^sub>0 : ug (smono (tsubst \<theta> (TVar \<alpha>)))"
      unfolding M\<^sub>0_def by (rule G21_M0_untypable[OF neq(6) neq(2) neq(3)])
    with T8 show ?thesis by blast
  qed simp
qed

subsection \<open>The restriction of Theorem 9 cannot be extended to let-expressions\<close>

text \<open>Formalization only (found by the read-only audit of stage 8).  Theorem 9 fails also for
  the let-expression \<open>let y = (a/u)\<cdot>y in (y/a)\<cdot>((y/b)\<cdot>id)\<close> (\<open>mlet\<close>, the construction of
  Section 3.4), that is \<open>M \<circ> ((N/y)\<cdot>id)\<close> with \<open>N\<close> and \<open>M\<close> without environment composition, in
  the context \<open>\<forall>\<alpha>.{y : \<alpha>}{a : \<delta>\<^sub>1}{b : \<delta>\<^sub>2}\<rho>\<^sub>0\<close>, with the expected type
  \<open>{a : W(\<kappa> \<rightarrow> \<kappa>)}{b : W((\<kappa> \<rightarrow> \<kappa>) \<rightarrow> (\<kappa> \<rightarrow> \<kappa>))}{y : W(\<kappa> \<rightarrow> \<kappa>)}\<rho>\<^sub>0\<close>, where
  \<open>W(k) = {u : \<delta>\<^sub>1}{w : k}\<rho>\<^sub>t\<close> (\<open>let_ce_A\<close>, \<open>let_ce_W\<close>).  In the extension \<open>(a/u)\<cdot>y\<close>, infer gives
  the instance of the type of \<open>y\<close> the type \<open>{u : \<gamma>}\<rho>\<close> with the fresh environment type variable
  \<open>\<rho>\<close> of the case \<open>(M/x)\<cdot>N\<close>, which is not in the context.  So the case \<open>M \<circ> N\<close> cannot quantify
  the type variables of the binding of \<open>w\<close>, which the two uses of \<open>y\<close> in \<open>M\<close> need at the types
  \<open>\<kappa> \<rightarrow> \<kappa>\<close> and \<open>(\<kappa> \<rightarrow> \<kappa>) \<rightarrow> (\<kappa> \<rightarrow> \<kappa>)\<close>, while \<open>\<triangleright>\<close> can (as in note G39).  Variables:
  \<open>y = 0\<close>, \<open>a = 1\<close>, \<open>b = 2\<close>, \<open>u = 3\<close>, \<open>w = 4\<close>; type variables: \<open>\<alpha> = 0\<close>, \<open>\<delta>\<^sub>1 = 1\<close>, \<open>\<delta>\<^sub>2 = 2\<close>,
  \<open>\<kappa> = 3\<close>.\<close>

definition let_ce_rho0 :: evar where "let_ce_rho0 = EVar {|0, 1, 2|} 0"
definition let_ce_rhot :: evar where "let_ce_rhot = EVar {|3, 4|} 0"
definition let_ce_W :: "ty \<Rightarrow> envty" where "let_ce_W k = \<lbrace>3 : TVar 1\<rbrace> \<lbrace>4 : k\<rbrace> Env fmempty let_ce_rhot"
definition let_ce_E :: envty where "let_ce_E = \<lbrace>0 : TVar 0\<rbrace> \<lbrace>1 : TVar 1\<rbrace> \<lbrace>2 : TVar 2\<rbrace> Env fmempty let_ce_rho0"
definition let_ce_N :: trm where "let_ce_N = Extn (Var 1) 3 (Var 0)"
definition let_ce_M :: trm where "let_ce_M = Extn (Var 0) 1 (Extn (Var 0) 2 Id)"
definition let_ce_k :: ty where "let_ce_k = TVar 3 \<rightarrow> TVar 3"
definition let_ce_A :: ty where
  "let_ce_A = TEnv (\<lbrace>1 : TEnv (let_ce_W let_ce_k)\<rbrace> \<lbrace>2 : TEnv (let_ce_W (let_ce_k \<rightarrow> let_ce_k))\<rbrace> \<lbrace>0 : TEnv (let_ce_W let_ce_k)\<rbrace> Env fmempty let_ce_rho0)"
definition let_ce_V :: "(tvar + evar) fset" where
  "let_ce_V = {|Inl 0, Inl 1, Inl 2, Inl 3, Inr let_ce_rho0, Inr let_ce_rhot|}"

lemma let_ce_mlet: "Comp let_ce_M (Extn let_ce_N 0 Id) = mlet 0 let_ce_N let_ce_M"
  by (simp add: mlet_def)

lemma ftv_let_ce_W: "ftv_env (let_ce_W k) = insert (Inl 1) (insert (Inr let_ce_rhot) (ftv k))"
proof -
  have "ftv_env (\<lbrace>3 : TVar 1\<rbrace> \<lbrace>4 : k\<rbrace> Env fmempty let_ce_rhot) = ftv (TVar 1) \<union> ftv_env (\<lbrace>4 : k\<rbrace> Env fmempty let_ce_rhot)"
    by (rule ftv_env_ext) simp
  then show ?thesis by (auto simp: let_ce_W_def ftv_single_env)
qed

lemma ftv_let_ce_E: "ftv_env let_ce_E = {Inl 0, Inl 1, Inl 2, Inr let_ce_rho0}"
proof -
  have a: "ftv_env (\<lbrace>0 : TVar 0\<rbrace> \<lbrace>1 : TVar 1\<rbrace> \<lbrace>2 : TVar 2\<rbrace> Env fmempty let_ce_rho0) =
      ftv (TVar 0) \<union> ftv_env (\<lbrace>1 : TVar 1\<rbrace> \<lbrace>2 : TVar 2\<rbrace> Env fmempty let_ce_rho0)"
    by (rule ftv_env_ext) simp
  have b: "ftv_env (\<lbrace>1 : TVar 1\<rbrace> \<lbrace>2 : TVar 2\<rbrace> Env fmempty let_ce_rho0) =
      ftv (TVar 1) \<union> ftv_env (\<lbrace>2 : TVar 2\<rbrace> Env fmempty let_ce_rho0)"
    by (rule ftv_env_ext) simp
  show ?thesis unfolding let_ce_E_def a b by (auto simp: ftv_single_env)
qed

lemma let_ce_inv: "infer_inv {|0|} let_ce_E let_ce_A let_ce_V"
proof -
  note e1 = ftv_let_ce_E
  have e2: "ftv let_ce_A = {Inl 1, Inl 3, Inr let_ce_rhot, Inr let_ce_rho0}"
  proof -
    let ?T1 = "TEnv (let_ce_W let_ce_k)" and ?T2 = "TEnv (let_ce_W (let_ce_k \<rightarrow> let_ce_k))"
    have a: "ftv_env (\<lbrace>1 : ?T1\<rbrace> \<lbrace>2 : ?T2\<rbrace> \<lbrace>0 : ?T1\<rbrace> Env fmempty let_ce_rho0) =
        ftv ?T1 \<union> ftv_env (\<lbrace>2 : ?T2\<rbrace> \<lbrace>0 : ?T1\<rbrace> Env fmempty let_ce_rho0)"
      by (rule ftv_env_ext) simp
    have b: "ftv_env (\<lbrace>2 : ?T2\<rbrace> \<lbrace>0 : ?T1\<rbrace> Env fmempty let_ce_rho0) =
        ftv ?T2 \<union> ftv_env (\<lbrace>0 : ?T1\<rbrace> Env fmempty let_ce_rho0)"
      by (rule ftv_env_ext) simp
    show ?thesis unfolding let_ce_A_def ftv.simps(2) a b by (auto simp: ftv_single_env ftv_let_ce_W let_ce_k_def)
  qed
  show ?thesis
    unfolding infer_inv_def e1 e2
    by (auto simp: let_ce_E_def let_ce_A_def let_ce_W_def let_ce_k_def let_ce_V_def let_ce_rho0_def let_ce_rhot_def)
qed

lemma let_ce_typing: "sforall_set {|0|} let_ce_E \<triangleright> Comp let_ce_M (Extn let_ce_N 0 Id) : let_ce_A"
proof -
  let ?m = "fmupd (0::var) (SBnd 0) (fmupd 1 (SVar 1) (fmupd 2 (SVar 2) fmempty))"
  have \<epsilon>: "sforall_set {|0|} let_ce_E = SE ?m let_ce_rho0" by (simp add: let_ce_E_def sforall_set_def fmmap_fmupd)
  have v\<epsilon>: "valid_senv (SE ?m let_ce_rho0)" by (simp add: let_ce_rho0_def)
  let ?H2 = "\<lbrace>4 : TVar 5 \<rightarrow> TVar 5\<rbrace> Env fmempty let_ce_rhot"
  have t_a: "SE ?m let_ce_rho0 \<triangleright> Var 1 : TVar 1"
    by (rule sd_Var'[where h = TVar and \<sigma> = "SVar 1"]) (use v\<epsilon> in simp_all)
  have t_y: "SE ?m let_ce_rho0 \<triangleright> Var 0 : TEnv (\<lbrace>3 : TVar 7\<rbrace> ?H2)"
    by (rule sd_Var'[where h = "\<lambda>_. TEnv (\<lbrace>3 : TVar 7\<rbrace> ?H2)" and \<sigma> = "SBnd 0"])
      (use v\<epsilon> in \<open>simp_all add: let_ce_rhot_def\<close>)
  have tNv: "SE ?m let_ce_rho0 \<triangleright> let_ce_N : TEnv (let_ce_W (TVar 5 \<rightarrow> TVar 5))"
    unfolding let_ce_N_def by (rule sd_Extn'[OF t_a t_y refl]) (simp_all add: let_ce_W_def)
  have tId: "SE ?m let_ce_rho0 \<triangleright> Id : TEnv (\<lbrace>0 : TVar 6\<rbrace> \<lbrace>1 : TVar 1\<rbrace> \<lbrace>2 : TVar 2\<rbrace> Env fmempty let_ce_rho0)"
    by (rule sd_Id'[where h = "\<lambda>_. TVar 6"]) (use v\<epsilon> in \<open>simp_all add: fmmap_fmupd\<close>)
  let ?HN = "\<lbrace>0 : TEnv (let_ce_W (TVar 5 \<rightarrow> TVar 5))\<rbrace> \<lbrace>1 : TVar 1\<rbrace> \<lbrace>2 : TVar 2\<rbrace> Env fmempty let_ce_rho0"
  have tN: "SE ?m let_ce_rho0 \<triangleright> Extn let_ce_N 0 Id : TEnv ?HN"
    by (rule sd_Extn'[OF tNv tId refl]) simp_all
  have F0: "Ftv_env (sforall_set {|0|} let_ce_E) = {1, 2}" by (auto simp: Ftv_sforall_set ftv_let_ce_E)
  have F: "Ftv_env (SE ?m let_ce_rho0) = {1, 2}" using F0 by (simp only: \<epsilon>)
  have fW: "ftv (TEnv (let_ce_W (TVar 5 \<rightarrow> TVar 5))) = {Inl 1, Inl 5, Inr let_ce_rhot}"
    by (auto simp: ftv_let_ce_W)
  have lk: "elookup ?HN z = (if 0 = z then Some (TEnv (let_ce_W (TVar 5 \<rightarrow> TVar 5)))
      else if 1 = z then Some (TVar 1) else if 2 = z then Some (TVar 2) else None)" for z
    by simp
  have cv: "clos_vars ?HN {1, 2} = {5}"
  proof (rule set_eqI)
    fix b
    show "b \<in> clos_vars ?HN {1, 2} \<longleftrightarrow> b \<in> {5}"
    proof
      assume "b \<in> clos_vars ?HN {1, 2}"
      then have mem: "b \<notin> {1, 2} \<and> (\<exists>!z. \<exists>A. elookup ?HN z = Some A \<and> Inl b \<in> ftv A)"
        by (simp only: clos_vars_def mem_Collect_eq simp_thms)
      then have nb: "b \<notin> {1, 2}" and ex: "\<exists>!z. \<exists>A. elookup ?HN z = Some A \<and> Inl b \<in> ftv A"
        by (rule conjunct1, rule conjunct2)
      from ex1_implies_ex[OF ex] obtain z A where zA: "elookup ?HN z = Some A" and bA: "Inl b \<in> ftv A"
        by blast
      from zA have "A = TEnv (let_ce_W (TVar 5 \<rightarrow> TVar 5)) \<or> A = TVar 1 \<or> A = TVar 2"
        by (simp only: lk) (auto split: if_splits)
      then show "b \<in> {5}" by (elim disjE) (use bA nb fW in simp_all)
    next
      assume "b \<in> {5}"
      then have b: "b = 5" by simp
      have "\<exists>!z. \<exists>A. elookup ?HN z = Some A \<and> Inl 5 \<in> ftv A"
      proof (rule ex1I[of _ 0])
        show "\<exists>A. elookup ?HN 0 = Some A \<and> Inl 5 \<in> ftv A" using fW by simp
      next
        fix z
        assume "\<exists>A. elookup ?HN z = Some A \<and> Inl 5 \<in> ftv A"
        then obtain A where zA: "elookup ?HN z = Some A" and fA: "Inl 5 \<in> ftv A" by blast
        show "z = 0"
        proof (rule ccontr)
          assume z0: "z \<noteq> 0"
          from zA z0 have "A = TVar 1 \<or> A = TVar 2" by (simp only: lk) (auto split: if_splits)
          with fA show False by auto
        qed
      qed
      moreover have "(5::tvar) \<notin> {1, 2}" by simp
      ultimately show "b \<in> clos_vars ?HN {1, 2}" unfolding b clos_vars_def mem_Collect_eq by (intro conjI)
    qed
  qed
  have cl: "closure ?HN (Ftv_env (SE ?m let_ce_rho0)) = sforall_set {|5|} ?HN"
    unfolding closure_sforall_set F cv Abs_fset_singleton ..
  have vS: "valid_senv (sforall_set {|5|} ?HN)" by (simp add: let_ce_rho0_def let_ce_rhot_def let_ce_W_def)
  have inst: "elookup (sinst_env (\<lambda>_. k) (sforall_set {|5|} ?HN)) 0 = Some (TEnv (let_ce_W (k \<rightarrow> k)))" for k
    by (simp add: sinst_env_sforall_set elookup_esubst qsubst_def let_ce_W_def fmmap_fmupd)
  have tY1: "sforall_set {|5|} ?HN \<triangleright> Var 0 : TEnv (let_ce_W let_ce_k)"
    using vS _ inst[of "TVar 3"] unfolding let_ce_k_def by (rule sdtyping_Var_sinst) simp
  have tY2: "sforall_set {|5|} ?HN \<triangleright> Var 0 : TEnv (let_ce_W (let_ce_k \<rightarrow> let_ce_k))"
    using vS _ inst[of let_ce_k] by (rule sdtyping_Var_sinst) (simp add: let_ce_k_def)
  have tId2: "sforall_set {|5|} ?HN \<triangleright> Id : TEnv (sinst_env (\<lambda>_. TVar 3) (sforall_set {|5|} ?HN))"
    by (rule sdtyping.Id) (use vS in simp_all)
  have eId2: "sinst_env (\<lambda>_. TVar 3) (sforall_set {|5|} ?HN) =
      \<lbrace>2 : TVar 2\<rbrace> (\<lbrace>0 : TEnv (let_ce_W let_ce_k)\<rbrace> \<lbrace>1 : TVar 1\<rbrace> Env fmempty let_ce_rho0)"
  proof (rule env_eqI)
    show "erow (sinst_env (\<lambda>_. TVar 3) (sforall_set {|5|} ?HN)) =
        erow (\<lbrace>2 : TVar 2\<rbrace> (\<lbrace>0 : TEnv (let_ce_W let_ce_k)\<rbrace> \<lbrace>1 : TVar 1\<rbrace> Env fmempty let_ce_rho0))"
      by (simp add: sinst_env_sforall_set qsubst_def)
    fix z
    show "elookup (sinst_env (\<lambda>_. TVar 3) (sforall_set {|5|} ?HN)) z =
        elookup (\<lbrace>2 : TVar 2\<rbrace> (\<lbrace>0 : TEnv (let_ce_W let_ce_k)\<rbrace> \<lbrace>1 : TVar 1\<rbrace> Env fmempty let_ce_rho0)) z"
      by (simp add: sinst_env_sforall_set elookup_esubst qsubst_def let_ce_W_def let_ce_k_def fmmap_fmupd)
  qed
  have tIn: "sforall_set {|5|} ?HN \<triangleright> Extn (Var 0) 2 Id :
      TEnv (\<lbrace>2 : TEnv (let_ce_W (let_ce_k \<rightarrow> let_ce_k))\<rbrace> (\<lbrace>0 : TEnv (let_ce_W let_ce_k)\<rbrace> \<lbrace>1 : TVar 1\<rbrace> Env fmempty let_ce_rho0))"
    by (rule sd_Extn'[OF tY2 tId2[unfolded eId2] refl]) simp_all
  have eIn: "\<lbrace>2 : TEnv (let_ce_W (let_ce_k \<rightarrow> let_ce_k))\<rbrace> (\<lbrace>0 : TEnv (let_ce_W let_ce_k)\<rbrace> \<lbrace>1 : TVar 1\<rbrace> Env fmempty let_ce_rho0) =
      \<lbrace>1 : TVar 1\<rbrace> (\<lbrace>2 : TEnv (let_ce_W (let_ce_k \<rightarrow> let_ce_k))\<rbrace> \<lbrace>0 : TEnv (let_ce_W let_ce_k)\<rbrace> Env fmempty let_ce_rho0)"
    by (rule env_eqI) auto
  have tM: "sforall_set {|5|} ?HN \<triangleright> let_ce_M : let_ce_A"
    unfolding let_ce_M_def let_ce_A_def by (rule sd_Extn'[OF tY1 tIn eIn]) simp_all
  show ?thesis
  proof (rule sdtyping.Comp)
    show "sforall_set {|0|} let_ce_E \<triangleright> Extn let_ce_N 0 Id : TEnv ?HN" using tN by (simp only: \<epsilon>)
    show "closure ?HN (Ftv_env (sforall_set {|0|} let_ce_E)) \<triangleright> let_ce_M : let_ce_A"
      unfolding \<epsilon> cl by (rule tM)
  qed
qed

text \<open>A typing of \<open>(N/y)\<cdot>id\<close>, the term of the first call of infer on the let-expression, in
  which the type of \<open>y\<close> has no binding of \<open>w\<close> (for the restricted Theorem 9 on the first call).\<close>

definition let_ce_rho9 :: evar where "let_ce_rho9 = EVar {|3|} 0"
definition let_ce_G :: envty where
  "let_ce_G = \<lbrace>0 : TEnv (\<lbrace>3 : TVar 1\<rbrace> Env fmempty let_ce_rho9)\<rbrace> \<lbrace>1 : TVar 1\<rbrace> \<lbrace>2 : TVar 2\<rbrace> Env fmempty let_ce_rho0"

lemma let_ce_first_typing: "sforall_set {|0|} let_ce_E \<triangleright> Extn let_ce_N 0 Id : TEnv let_ce_G"
proof -
  let ?m = "fmupd (0::var) (SBnd 0) (fmupd 1 (SVar 1) (fmupd 2 (SVar 2) fmempty))"
  have \<epsilon>: "sforall_set {|0|} let_ce_E = SE ?m let_ce_rho0" by (simp add: let_ce_E_def sforall_set_def fmmap_fmupd)
  have v\<epsilon>: "valid_senv (SE ?m let_ce_rho0)" by (simp add: let_ce_rho0_def)
  have t_a: "SE ?m let_ce_rho0 \<triangleright> Var 1 : TVar 1"
    by (rule sd_Var'[where h = TVar and \<sigma> = "SVar 1"]) (use v\<epsilon> in simp_all)
  have t_y: "SE ?m let_ce_rho0 \<triangleright> Var 0 : TEnv (\<lbrace>3 : TVar 7\<rbrace> Env fmempty let_ce_rho9)"
    by (rule sd_Var'[where h = "\<lambda>_. TEnv (\<lbrace>3 : TVar 7\<rbrace> Env fmempty let_ce_rho9)" and \<sigma> = "SBnd 0"])
      (use v\<epsilon> in \<open>simp_all add: let_ce_rho9_def\<close>)
  have tNv: "SE ?m let_ce_rho0 \<triangleright> let_ce_N : TEnv (\<lbrace>3 : TVar 1\<rbrace> Env fmempty let_ce_rho9)"
    unfolding let_ce_N_def by (rule sd_Extn'[OF t_a t_y refl]) simp_all
  have tId: "SE ?m let_ce_rho0 \<triangleright> Id : TEnv (\<lbrace>0 : TVar 6\<rbrace> \<lbrace>1 : TVar 1\<rbrace> \<lbrace>2 : TVar 2\<rbrace> Env fmempty let_ce_rho0)"
    by (rule sd_Id'[where h = "\<lambda>_. TVar 6"]) (use v\<epsilon> in \<open>simp_all add: fmmap_fmupd\<close>)
  have "SE ?m let_ce_rho0 \<triangleright> Extn let_ce_N 0 Id : TEnv let_ce_G"
    unfolding let_ce_G_def by (rule sd_Extn'[OF tNv tId refl]) simp_all
  then show ?thesis by (simp only: \<epsilon>)
qed

lemma sforall_set_VarE:
  assumes "sforall_set As F \<triangleright> Var x : Y"
  obtains f where "\<forall>i. valid_ty (f i)" and "elookup (esubst (qsubst (fset As) f) F) x = Some Y"
proof -
  obtain m \<rho> where e: "sforall_set As F = SE m \<rho>" by (cases "sforall_set As F")
  from assms e have "SE m \<rho> \<triangleright> Var x : Y" by simp
  then obtain \<sigma> f where lk: "fmlookup m x = Some \<sigma>" and Y: "Y = sinst f \<sigma>" and f: "\<forall>i. valid_ty (f i)"
    by (auto elim: sdtyping_SE_VarE)
  have "elookup (sinst_env f (SE m \<rho>)) x = Some Y" using lk Y by simp
  then have "elookup (sinst_env f (sforall_set As F)) x = Some Y" by (simp only: e)
  then have "elookup (esubst (qsubst (fset As) f) F) x = Some Y" by (simp only: sinst_env_sforall_set)
  with f show ?thesis by (rule that)
qed

lemma let_ce_Inl0_G: "Inl 0 \<notin> ftv_env let_ce_G"
  by (auto simp: let_ce_G_def ftv_env_iff simp del: ftv_env.simps split: if_splits)

text \<open>No run of infer succeeds on the let-expression (every run fails).\<close>

lemma let_ce_infer_fails:
  assumes run: "infer {|0|} let_ce_E (Comp let_ce_M (Extn let_ce_N 0 Id)) let_ce_A let_ce_V r"
  shows "r = None"
proof (rule ccontr)
  assume "r \<noteq> None"
  then obtain \<theta> V' where "r = Some (\<theta>, V')" by auto
  with run have r': "infer {|0|} let_ce_E (Comp let_ce_M (Extn let_ce_N 0 Id)) let_ce_A let_ce_V (Some (\<theta>, V'))" by simp
  then obtain \<rho>\<^sub>1 \<theta>\<^sub>1 V\<^sub>1 \<theta>\<^sub>2 where \<rho>\<^sub>1: "Inr \<rho>\<^sub>1 |\<notin>| let_ce_V" "pvar \<rho>\<^sub>1 = {||}"
    and r1: "infer {|0|} let_ce_E (Extn let_ce_N 0 Id) (TEnv (Env fmempty \<rho>\<^sub>1)) (finsert (Inr \<rho>\<^sub>1) let_ce_V) (Some (\<theta>\<^sub>1, V\<^sub>1))"
    and r2: "infer (comp_qvars {|0|} let_ce_E \<theta>\<^sub>1 \<rho>\<^sub>1) (snd \<theta>\<^sub>1 \<rho>\<^sub>1) let_ce_M (tsubst \<theta>\<^sub>1 let_ce_A) V\<^sub>1 (Some (\<theta>\<^sub>2, V'))"
    by (rule infer_Comp_SomeE)
  note CI = Comp_inv[OF let_ce_inv \<rho>\<^sub>1]
  have inv1: "infer_inv {|0|} let_ce_E (TEnv (Env fmempty \<rho>\<^sub>1)) (finsert (Inr \<rho>\<^sub>1) let_ce_V)" by (rule CI(1))
  have res1: "infer_res {|0|} let_ce_E (TEnv (Env fmempty \<rho>\<^sub>1)) (finsert (Inr \<rho>\<^sub>1) let_ce_V) \<theta>\<^sub>1 V\<^sub>1"
    using r1 inv1 refl by (rule infer_res_Some)
  have v\<theta>1: "valid_subst \<theta>\<^sub>1" using res1 by (simp add: infer_res_def res_on_def)
  \<comment> \<open>Step 1: the first call is principal (Theorem 9 for the term without composition).\<close>
  have vG9: "valid_env let_ce_G" by (simp add: let_ce_G_def let_ce_rho0_def let_ce_rho9_def)
  let ?\<tau> = "(fst id_subst, (snd id_subst)(\<rho>\<^sub>1 := let_ce_G))"
  have v\<tau>: "valid_subst ?\<tau>" by (rule valid_subst_snd_upd[OF valid_id_subst vG9]) (use \<rho>\<^sub>1(2) in simp_all)
  have As\<tau>: "\<forall>a \<in> fset {|0|}. Inl a \<notin> svar ?\<tau>"
  proof -
    have "svar ?\<tau> \<subseteq> svar id_subst \<union> insert (Inr \<rho>\<^sub>1) (ftv_env let_ce_G)" by (rule svar_snd_upd)
    moreover have "svar id_subst = {}" by (simp add: svar_def sdom_def id_subst_def)
    ultimately show ?thesis using let_ce_Inl0_G by auto
  qed
  have \<rho>\<^sub>1E: "Inr \<rho>\<^sub>1 \<notin> ftv_env let_ce_E" using \<rho>\<^sub>1(1) by (auto simp: ftv_let_ce_E let_ce_V_def)
  have e\<tau>E: "esubst ?\<tau> let_ce_E = let_ce_E"
  proof -
    have "esubst ?\<tau> let_ce_E = esubst id_subst let_ce_E"
    proof (rule sagree_esubst, intro ballI)
      fix v
      assume "v \<in> ftv_env let_ce_E"
      then have "v \<noteq> Inr \<rho>\<^sub>1" using \<rho>\<^sub>1E by blast
      then show "vimg ?\<tau> v = vimg id_subst v" by (cases v) auto
    qed
    then show ?thesis by simp
  qed
  have ty1: "sforall_set {|0|} (esubst ?\<tau> let_ce_E) \<triangleright> Extn let_ce_N 0 Id : tsubst ?\<tau> (TEnv (Env fmempty \<rho>\<^sub>1))"
  proof -
    have "tsubst ?\<tau> (TEnv (Env fmempty \<rho>\<^sub>1)) = TEnv let_ce_G" by (simp add: id_subst_def)
    with let_ce_first_typing show ?thesis by (simp only: e\<tau>E)
  qed
  have cfN: "comp_free (Extn let_ce_N 0 Id)" by (simp add: let_ce_N_def)
  obtain \<theta>\<^sub>1' V\<^sub>1' \<mu>\<^sub>1 where r1S: "Some (\<theta>\<^sub>1, V\<^sub>1) = Some (\<theta>\<^sub>1', V\<^sub>1')" and v\<mu>1: "valid_subst \<mu>\<^sub>1"
    and m1: "\<forall>v \<in> (ftv_env let_ce_E - Inl ` fset {|0|}) \<union> ftv (TEnv (Env fmempty \<rho>\<^sub>1)).
      vimg ?\<tau> v = tsubst \<mu>\<^sub>1 (vimg \<theta>\<^sub>1' v)"
    by (rule complete_forD[OF complete_comp_free[OF cfN] inv1 v\<tau> As\<tau> ty1 r1])
  from r1S have \<theta>\<^sub>1': "\<theta>\<^sub>1' = \<theta>\<^sub>1" by simp
  have eG: "esubst \<mu>\<^sub>1 (snd \<theta>\<^sub>1 \<rho>\<^sub>1) = let_ce_G"
  proof -
    have "Inr \<rho>\<^sub>1 \<in> (ftv_env let_ce_E - Inl ` fset {|0|}) \<union> ftv (TEnv (Env fmempty \<rho>\<^sub>1))" by simp
    with m1 have "vimg ?\<tau> (Inr \<rho>\<^sub>1) = tsubst \<mu>\<^sub>1 (vimg \<theta>\<^sub>1' (Inr \<rho>\<^sub>1))" by blast
    then show ?thesis using \<theta>\<^sub>1' by (simp add: id_subst_def)
  qed
  \<comment> \<open>Step 2: the shape of the result of the first call (Theorem 7).\<close>
  have sound1: "sforall_set {|0|} (esubst \<theta>\<^sub>1 let_ce_E) \<triangleright> Extn let_ce_N 0 Id : TEnv (snd \<theta>\<^sub>1 \<rho>\<^sub>1)"
    using Theorem_7[OF r1 inv1] by (simp only: Lemma_9(5)[OF r1 inv1] tsubst_TEnv esubst_var)
  from sound1 obtain A' H where sh: "snd \<theta>\<^sub>1 \<rho>\<^sub>1 = \<lbrace>0 : A'\<rbrace> H"
    and tNv1: "sforall_set {|0|} (esubst \<theta>\<^sub>1 let_ce_E) \<triangleright> let_ce_N : A'" and x0H: "0 |\<notin>| edom H"
    by (auto elim: sdtyping_ExtnE)
  from tNv1 obtain A'' H2 where shA: "A' = TEnv (\<lbrace>3 : A''\<rbrace> H2)" and x3: "3 |\<notin>| edom H2"
    unfolding let_ce_N_def by (auto elim: sdtyping_ExtnE)
  \<comment> \<open>Step 3: the type of y in the result has no binding of w.\<close>
  have vS1: "valid_env (snd \<theta>\<^sub>1 \<rho>\<^sub>1)" using v\<theta>1 by (rule valid_substD(2))
  have vA': "valid_ty A'" using vS1 x0H by (simp add: sh valid_env_ext)
  then have v3: "valid_env (\<lbrace>3 : A''\<rbrace> H2)" by (simp add: shA)
  then have x3p: "3 |\<in>| pvar (erow H2)" using x3 by (simp add: valid_env_ext)
  have lk0: "elookup (snd \<theta>\<^sub>1 \<rho>\<^sub>1) 0 = Some A'" by (simp add: sh)
  have "elookup (esubst \<mu>\<^sub>1 (snd \<theta>\<^sub>1 \<rho>\<^sub>1)) 0 = Some (tsubst \<mu>\<^sub>1 A')"
    using v\<mu>1 vS1 lk0 by (rule elookup_esubst_valid)
  then have "tsubst \<mu>\<^sub>1 A' = TEnv (\<lbrace>3 : TVar 1\<rbrace> Env fmempty let_ce_rho9)" by (simp add: eG let_ce_G_def)
  then have e3: "esubst \<mu>\<^sub>1 (\<lbrace>3 : A''\<rbrace> H2) = \<lbrace>3 : TVar 1\<rbrace> Env fmempty let_ce_rho9" by (simp add: shA)
  have "edom (esubst \<mu>\<^sub>1 (\<lbrace>3 : A''\<rbrace> H2)) = {|3|}" by (simp add: e3)
  then have "edom H2 |\<subseteq>| {|3|}" by (auto simp: edom_esubst)
  with x3 have eH2: "edom H2 = {||}" by auto
  have "H2 = Env fmempty (erow H2)"
    by (rule env_eqI) (use eH2 in \<open>simp_all add: elookup_None_iff\<close>)
  then obtain \<rho>\<^sub>6 where H2e: "H2 = Env fmempty \<rho>\<^sub>6" by blast
  have x6: "3 |\<in>| pvar \<rho>\<^sub>6" using x3p by (simp add: H2e)
  \<comment> \<open>Step 4: the second call would type M in a context where both uses of y have the same
    binding of w (Theorem 7).\<close>
  let ?Bs = "comp_qvars {|0|} let_ce_E \<theta>\<^sub>1 \<rho>\<^sub>1"
  have inv2: "infer_inv ?Bs (snd \<theta>\<^sub>1 \<rho>\<^sub>1) (tsubst \<theta>\<^sub>1 let_ce_A) V\<^sub>1" using res1 by (rule CI(2))
  have res2: "infer_res ?Bs (snd \<theta>\<^sub>1 \<rho>\<^sub>1) (tsubst \<theta>\<^sub>1 let_ce_A) V\<^sub>1 \<theta>\<^sub>2 V'"
    using r2 inv2 refl by (rule infer_res_Some)
  have v\<theta>2: "valid_subst \<theta>\<^sub>2" using res2 by (simp add: infer_res_def res_on_def)
  have Bs2: "\<forall>\<beta> \<in> fset ?Bs. Inl \<beta> \<notin> svar \<theta>\<^sub>2" using res2 inv2 by (rule infer_res_As)
  have T7: "sforall_set ?Bs (esubst \<theta>\<^sub>2 (snd \<theta>\<^sub>1 \<rho>\<^sub>1)) \<triangleright> let_ce_M : tsubst \<theta>\<^sub>2 (tsubst \<theta>\<^sub>1 let_ce_A)"
    using Theorem_7[OF r2 inv2] by (simp only: Lemma_9(5)[OF r2 inv2])
  let ?F2 = "esubst \<theta>\<^sub>2 (snd \<theta>\<^sub>1 \<rho>\<^sub>1)"
  from T7 obtain Y1 C1 HH1 where eT: "tsubst \<theta>\<^sub>2 (tsubst \<theta>\<^sub>1 let_ce_A) = TEnv (\<lbrace>1 : Y1\<rbrace> HH1)"
    and tY1: "sforall_set ?Bs ?F2 \<triangleright> Var 0 : Y1"
    and tIn: "sforall_set ?Bs ?F2 \<triangleright> Extn (Var 0) 2 Id : TEnv (\<lbrace>1 : C1\<rbrace> HH1)"
    unfolding let_ce_M_def by (auto elim: sdtyping_ExtnE)
  from tIn obtain Y2 HH2 where eIn: "\<lbrace>1 : C1\<rbrace> HH1 = \<lbrace>2 : Y2\<rbrace> HH2"
    and tY2: "sforall_set ?Bs ?F2 \<triangleright> Var 0 : Y2"
    by (auto elim: sdtyping_ExtnE)
  obtain f1 where l1: "elookup (esubst (qsubst (fset ?Bs) f1) ?F2) 0 = Some Y1"
    using tY1 by (rule sforall_set_VarE)
  obtain f2 where l2: "elookup (esubst (qsubst (fset ?Bs) f2) ?F2) 0 = Some Y2"
    using tY2 by (rule sforall_set_VarE)
  have lkF2: "elookup ?F2 0 = Some (tsubst \<theta>\<^sub>2 A')" using v\<theta>2 vS1 lk0 by (rule elookup_esubst_valid)
  have eA': "tsubst \<theta>\<^sub>2 A' = TEnv (\<lbrace>3 : tsubst \<theta>\<^sub>2 A''\<rbrace> snd \<theta>\<^sub>2 \<rho>\<^sub>6)"
  proof -
    have x6': "3 |\<in>| pvar (erow (Env fmempty \<rho>\<^sub>6))" using x6 by simp
    have "esubst \<theta>\<^sub>2 (\<lbrace>3 : A''\<rbrace> Env fmempty \<rho>\<^sub>6) = \<lbrace>3 : tsubst \<theta>\<^sub>2 A''\<rbrace> esubst \<theta>\<^sub>2 (Env fmempty \<rho>\<^sub>6)"
      using v\<theta>2 x6' by (rule esubst_ext)
    then show ?thesis by (simp add: shA H2e)
  qed
  \<comment> \<open>The binding of w in the two instances of the type of y.\<close>
  let ?W = "snd \<theta>\<^sub>2 \<rho>\<^sub>6"
  have inst_w: "\<exists>Ye. Y = TEnv Ye \<and>
      elookup Ye 4 = map_option (tsubst (qsubst (fset ?Bs) f)) (elookup ?W 4)"
    if "elookup (esubst (qsubst (fset ?Bs) f) ?F2) 0 = Some Y" for f Y
  proof -
    from that lkF2 have "Y = tsubst (qsubst (fset ?Bs) f) (tsubst \<theta>\<^sub>2 A')"
      by (simp add: elookup_esubst_tonly[OF snd_qsubst])
    then have Y: "Y = TEnv (esubst (qsubst (fset ?Bs) f) (\<lbrace>3 : tsubst \<theta>\<^sub>2 A''\<rbrace> ?W))"
      by (simp add: eA')
    have "elookup (esubst (qsubst (fset ?Bs) f) (\<lbrace>3 : tsubst \<theta>\<^sub>2 A''\<rbrace> ?W)) 4 =
        map_option (tsubst (qsubst (fset ?Bs) f)) (elookup ?W 4)"
      by (simp add: elookup_esubst_tonly[OF snd_qsubst])
    with Y show ?thesis by blast
  qed
  \<comment> \<open>The expected type gives these bindings the types \<open>K\<close> and \<open>K \<rightarrow> K\<close>.\<close>
  let ?AE = "\<lbrace>1 : TEnv (let_ce_W let_ce_k)\<rbrace> \<lbrace>2 : TEnv (let_ce_W (let_ce_k \<rightarrow> let_ce_k))\<rbrace> \<lbrace>0 : TEnv (let_ce_W let_ce_k)\<rbrace> Env fmempty let_ce_rho0"
  have vAE: "valid_env ?AE" using let_ce_inv by (simp add: infer_inv_def let_ce_A_def)
  have vAE1: "valid_env (esubst \<theta>\<^sub>1 ?AE)" using v\<theta>1 vAE by (rule valid_esubst)
  have eAE: "esubst \<theta>\<^sub>2 (esubst \<theta>\<^sub>1 ?AE) = \<lbrace>1 : Y1\<rbrace> HH1" using eT by (simp add: let_ce_A_def)
  have lkAE: "elookup (esubst \<theta>\<^sub>2 (esubst \<theta>\<^sub>1 ?AE)) z = Some (tsubst \<theta>\<^sub>2 (tsubst \<theta>\<^sub>1 T))"
    if "elookup ?AE z = Some T" for z T
  proof -
    have "elookup (esubst \<theta>\<^sub>1 ?AE) z = Some (tsubst \<theta>\<^sub>1 T)" using v\<theta>1 vAE that by (rule elookup_esubst_valid)
    then show ?thesis by (rule elookup_esubst_valid[OF v\<theta>2 vAE1])
  qed
  have Y1e: "Y1 = tsubst \<theta>\<^sub>2 (tsubst \<theta>\<^sub>1 (TEnv (let_ce_W let_ce_k)))"
  proof -
    have "elookup ?AE 1 = Some (TEnv (let_ce_W let_ce_k))" by simp
    then have "elookup (esubst \<theta>\<^sub>2 (esubst \<theta>\<^sub>1 ?AE)) 1 = Some (tsubst \<theta>\<^sub>2 (tsubst \<theta>\<^sub>1 (TEnv (let_ce_W let_ce_k))))"
      by (rule lkAE)
    then have "elookup (\<lbrace>1 : Y1\<rbrace> HH1) 1 = Some (tsubst \<theta>\<^sub>2 (tsubst \<theta>\<^sub>1 (TEnv (let_ce_W let_ce_k))))"
      by (simp only: eAE)
    then show ?thesis by simp
  qed
  have Y2e: "Y2 = tsubst \<theta>\<^sub>2 (tsubst \<theta>\<^sub>1 (TEnv (let_ce_W (let_ce_k \<rightarrow> let_ce_k))))"
  proof -
    have "elookup ?AE 2 = Some (TEnv (let_ce_W (let_ce_k \<rightarrow> let_ce_k)))" by simp
    then have "elookup (esubst \<theta>\<^sub>2 (esubst \<theta>\<^sub>1 ?AE)) 2 =
        Some (tsubst \<theta>\<^sub>2 (tsubst \<theta>\<^sub>1 (TEnv (let_ce_W (let_ce_k \<rightarrow> let_ce_k)))))"
      by (rule lkAE)
    then have "elookup (\<lbrace>1 : Y1\<rbrace> HH1) 2 = Some (tsubst \<theta>\<^sub>2 (tsubst \<theta>\<^sub>1 (TEnv (let_ce_W (let_ce_k \<rightarrow> let_ce_k)))))"
      by (simp only: eAE)
    then have a: "elookup HH1 2 = Some (tsubst \<theta>\<^sub>2 (tsubst \<theta>\<^sub>1 (TEnv (let_ce_W (let_ce_k \<rightarrow> let_ce_k)))))" by simp
    have "elookup (\<lbrace>1 : C1\<rbrace> HH1) 2 = elookup (\<lbrace>2 : Y2\<rbrace> HH2) 2" by (simp only: eIn)
    then have b: "elookup HH1 2 = Some Y2" by simp
    from a b show ?thesis by simp
  qed
  have vWt: "valid_env (let_ce_W k)" if "valid_ty k" for k using that by (simp add: let_ce_W_def let_ce_rhot_def)
  have w4: "elookup (esubst \<theta>\<^sub>2 (esubst \<theta>\<^sub>1 (let_ce_W k))) 4 = Some (tsubst \<theta>\<^sub>2 (tsubst \<theta>\<^sub>1 k))"
    if "valid_ty k" for k
  proof -
    have l4: "elookup (let_ce_W k) 4 = Some k" by (simp add: let_ce_W_def)
    have l1: "elookup (esubst \<theta>\<^sub>1 (let_ce_W k)) 4 = Some (tsubst \<theta>\<^sub>1 k)"
      using v\<theta>1 vWt[OF that] l4 by (rule elookup_esubst_valid)
    have v1: "valid_env (esubst \<theta>\<^sub>1 (let_ce_W k))" using v\<theta>1 vWt[OF that] by (rule valid_esubst)
    show ?thesis using v\<theta>2 v1 l1 by (rule elookup_esubst_valid)
  qed
  let ?K = "tsubst \<theta>\<^sub>2 (tsubst \<theta>\<^sub>1 let_ce_k)"
  obtain Y1' where Y1': "Y1 = TEnv Y1'"
    and w1: "elookup Y1' 4 = map_option (tsubst (qsubst (fset ?Bs) f1)) (elookup ?W 4)"
    using inst_w[OF l1] by blast
  obtain Y2' where Y2': "Y2 = TEnv Y2'"
    and w2: "elookup Y2' 4 = map_option (tsubst (qsubst (fset ?Bs) f2)) (elookup ?W 4)"
    using inst_w[OF l2] by blast
  have "elookup Y1' 4 = Some ?K"
    using Y1e Y1' w4[of let_ce_k] by (simp add: let_ce_k_def)
  with w1 obtain Z where Z: "elookup ?W 4 = Some Z" and z1: "tsubst (qsubst (fset ?Bs) f1) Z = ?K"
    by (cases "elookup ?W 4") auto
  have "elookup Y2' 4 = Some (?K \<rightarrow> ?K)"
    using Y2e Y2' w4[of "let_ce_k \<rightarrow> let_ce_k"] by (simp add: let_ce_k_def)
  with w2 Z have z2: "tsubst (qsubst (fset ?Bs) f2) Z = ?K \<rightarrow> ?K" by simp
  have idle: "tsubst (qsubst (fset ?Bs) f) Z = Z" for f
  proof (rule tsubst_qsubst_idle, intro ballI notI)
    fix \<beta>
    assume \<beta>: "\<beta> \<in> fset ?Bs" and \<beta>Z: "Inl \<beta> \<in> ftv Z"
    have "ftv Z \<subseteq> ftv_env ?W" using Z by (rule ftv_elookup_subset)
    also have "\<dots> \<subseteq> insert (Inr \<rho>\<^sub>6) (svar \<theta>\<^sub>2)" by (rule ftv_snd_svar)
    finally have "Inl \<beta> \<in> svar \<theta>\<^sub>2" using \<beta>Z by blast
    with Bs2 \<beta> show False by blast
  qed
  have zk: "Z = ?K" using z1 idle[of f1] by simp
  have zkk: "Z = ?K \<rightarrow> ?K" using z2 idle[of f2] by simp
  have "?K \<rightarrow> ?K = ?K" using trans[OF sym[OF zkk] zk] .
  with fun_neq_self show False by blast
qed

text \<open>So Theorem 9 fails also for this let-expression (an instance of the construction of
  Section 3.4): the assumptions of Definition 25 hold, the typing holds with \<open>\<tau>\<close> the identity,
  there is a run, and every run fails.\<close>

theorem Theorem_9_fails_let:
  shows "infer_inv {|0|} let_ce_E let_ce_A let_ce_V"
    and "ssubst_env id_subst (sforall_set {|0|} let_ce_E) \<triangleright> mlet 0 let_ce_N let_ce_M : tsubst id_subst let_ce_A"
    and "valid_subst id_subst" and "\<forall>\<beta> \<in> fset {|0|}. Inl \<beta> \<notin> svar id_subst"
    and "\<exists>r. infer {|0|} let_ce_E (mlet 0 let_ce_N let_ce_M) let_ce_A let_ce_V r"
    and "infer {|0|} let_ce_E (mlet 0 let_ce_N let_ce_M) let_ce_A let_ce_V r \<Longrightarrow> r = None"
    and "comp_free let_ce_N \<and> comp_free let_ce_M"
proof -
  show "infer_inv {|0|} let_ce_E let_ce_A let_ce_V" by (rule let_ce_inv)
  have idle: "ssubst_env id_subst \<epsilon> = \<epsilon>" for \<epsilon> by (rule ssubst_env_idle) simp
  show "ssubst_env id_subst (sforall_set {|0|} let_ce_E) \<triangleright> mlet 0 let_ce_N let_ce_M : tsubst id_subst let_ce_A"
    using let_ce_typing by (simp only: idle tsubst_id let_ce_mlet)
  show "valid_subst id_subst" by simp
  show "\<forall>\<beta> \<in> fset {|0|}. Inl \<beta> \<notin> svar id_subst" by (simp add: svar_def sdom_def id_subst_def)
  show "\<exists>r. infer {|0|} let_ce_E (mlet 0 let_ce_N let_ce_M) let_ce_A let_ce_V r" using let_ce_inv by (rule Theorem_6)
  show "r = None" if "infer {|0|} let_ce_E (mlet 0 let_ce_N let_ce_M) let_ce_A let_ce_V r"
    using that by (simp only: let_ce_mlet[symmetric]) (rule let_ce_infer_fails)
  show "comp_free let_ce_N \<and> comp_free let_ce_M" by (simp add: let_ce_N_def let_ce_M_def)
qed

text \<open>An instance: the first claim of Theorem 9 (infer terminates successfully) does not hold
  for all let-expressions whose two parts have no environment composition (compare
  \<open>Theorem_9_comp_free\<close> and \<open>Theorem_9_false\<close>).\<close>

corollary Theorem_9_false_let:
  "\<not> (\<forall>x N M As E A V \<tau>. comp_free N \<longrightarrow> comp_free M \<longrightarrow> infer_inv As E A V \<longrightarrow> valid_subst \<tau> \<longrightarrow>
      (\<forall>\<beta> \<in> fset As. Inl \<beta> \<notin> svar \<tau>) \<longrightarrow> ssubst_env \<tau> (sforall_set As E) \<triangleright> mlet x N M : tsubst \<tau> A \<longrightarrow>
      (\<exists>\<theta> V'. infer As E (mlet x N M) A V (Some (\<theta>, V'))))"
proof
  assume H: "\<forall>x N M As E A V \<tau>. comp_free N \<longrightarrow> comp_free M \<longrightarrow> infer_inv As E A V \<longrightarrow> valid_subst \<tau> \<longrightarrow>
      (\<forall>\<beta> \<in> fset As. Inl \<beta> \<notin> svar \<tau>) \<longrightarrow> ssubst_env \<tau> (sforall_set As E) \<triangleright> mlet x N M : tsubst \<tau> A \<longrightarrow>
      (\<exists>\<theta> V'. infer As E (mlet x N M) A V (Some (\<theta>, V')))"
  have cfN: "comp_free let_ce_N" and cfM: "comp_free let_ce_M" using Theorem_9_fails_let(7) by simp_all
  note As = Theorem_9_fails_let(4)
  from H[rule_format, OF cfN cfM Theorem_9_fails_let(1) Theorem_9_fails_let(3) As[rule_format]
      Theorem_9_fails_let(2)]
  obtain \<theta> V' where "infer {|0|} let_ce_E (mlet 0 let_ce_N let_ce_M) let_ce_A let_ce_V (Some (\<theta>, V'))"
    by blast
  then have "Some (\<theta>, V') = None" by (rule Theorem_9_fails_let(6))
  then show False by simp
qed

end
