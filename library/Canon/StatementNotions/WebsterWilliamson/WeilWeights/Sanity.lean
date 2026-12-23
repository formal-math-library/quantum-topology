import Canon.Lemmas.StatementNotions.WebsterWilliamson.AlgebraicQuotient
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Coefficients.NoWeights
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Reduction.SecondPage
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Site.ConstantConstructible
import Canon.Lemmas.StatementNotions.WebsterWilliamson.TripleValues
import Canon.StatementNotions.WebsterWilliamson.WeilHypercohomology.Sanity
import Canon.StatementNotions.WebsterWilliamson.WeilWeights

/-!
# Tests of the weights of hypercohomology

* A representation of the Weil group with one eigenvalue has the weight of this eigenvalue and no
  other, also if the geometric Frobenius automorphism is not semisimple.
* The power `m` of the half Tate sheaf on the point has the weight `-m`, in degree zero.
* The classifying stack of the multiplicative group has a class in every even degree, and its weight
  is the degree.
* The stack of the trivial braid on one strand is the multiplicative group, with the trivial action
  of the multiplicative group. Its cohomology in degree one has the weight two.
* On the point, let the geometric Frobenius automorphism act on a sheaf of rank two by a Jordan
  block with the eigenvalue `q`. Then its cohomology has dimension two, and all of it has the weight
  two.
* If it acts on a sheaf of rank one by the number `1 + √2`, then there is cohomology, but it has no
  weights.
-/

namespace WebsterWilliamson.Weil.RationalComplex.weightCohomology.Sanity

open CategoryTheory Limits Polynomial QuotientStack StatementNotions.WebsterWilliamson TensorProduct

noncomputable section

section Representations

variable {K : Type} [Field K] [CharZero K] (q : ℕ) (w : ℤ) (V : Rep.{1} K (Multiplicative ℤ))
  {c : K} {n : ℕ}

/-- If the geometric Frobenius automorphism has only one eigenvalue and this has the weight `w`,
then the part of weight `w` is everything. Generalised eigenvectors count. -/
theorem weightEigenspace_eq_top (h : (V.ρ (.ofAdd 1) - algebraMap K _ c) ^ n = 0)
    (hc : IsWeilNumber q w c) : weightEigenspace q w V = ⊤ :=
  eq_top_iff.2 fun x _ ↦ Submodule.mem_iSup_of_mem _ (Submodule.mem_iSup_of_mem hc
    ((Module.End.mem_maxGenEigenspace _ _ _).2 ⟨n, congr($h x)⟩))

/-- If the geometric Frobenius automorphism has only one eigenvalue and this has not the weight `w`,
then the part of weight `w` is zero. -/
theorem weightEigenspace_eq_bot (h : (V.ρ (.ofAdd 1) - algebraMap K _ c) ^ n = 0)
    (hc : ¬ IsWeilNumber q w c) : weightEigenspace q w V = ⊥ := by
  refine iSup₂_eq_bot.2 fun α hα ↦ Edge.maxGenEigenspace_eq_bot (p := (X - C c) ^ n) (fun x ↦ ?_) ?_
  · simpa using congr($h x)
  · rw [eval_pow, eval_sub, eval_X, eval_C]
    exact pow_ne_zero _ (sub_ne_zero.2 fun e ↦ hc (e ▸ hα))

variable {q V} in
/-- If the geometric Frobenius automorphism has only one eigenvalue, then everything has the weight
of this eigenvalue. -/
theorem finrank_eq_ite_isWeilNumber [Decidable (IsWeilNumber q w c)]
    (h : (V.ρ (.ofAdd 1) - algebraMap K _ c) ^ n = 0) :
    Module.finrank K ((weightFunctor q w).obj V) =
      if IsWeilNumber q w c then Module.finrank K V else 0 := by
  change Module.finrank K (weightEigenspace q w V) = _
  split_ifs with hc
  · rw [weightEigenspace_eq_top q w V h hc, finrank_top]
  · rw [weightEigenspace_eq_bot q w V h hc, finrank_bot]

variable {q V} in
/-- A line on which the geometric Frobenius automorphism acts by a Weil number has its weight. -/
theorem finrank_eq_ite (hq : 1 < q) {v : ℤ} (hc : IsWeilNumber q v c) (e : V ≃ₗ[K] K)
    (he : ∀ x, e (V.ρ (.ofAdd 1) x) = c * e x) :
    Module.finrank K ((weightFunctor q w).obj V) = if w = v then 1 else 0 := by
  have h : (V.ρ (.ofAdd 1) - algebraMap K _ c) ^ 1 = 0 := LinearMap.ext fun x ↦ by
    rw [pow_one, LinearMap.sub_apply, e.injective ((he x).trans (map_smul e c x).symm)]
    exact sub_self _
  change Module.finrank K (weightEigenspace q w V) = _
  split_ifs with hw
  · rw [weightEigenspace_eq_top q w V h (hw ▸ hc), finrank_top, e.finrank_eq, Module.finrank_self]
  · rw [weightEigenspace_eq_bot q w V h fun h' ↦
      hw (eq_of_isWeilNumber hq h' hc), finrank_bot]

variable {q V} in
/-- A plane on which the geometric Frobenius automorphism acts by a Jordan block whose eigenvalue is
a Weil number has the weight of this number. -/
theorem finrank_eq_ite_of_jordanBlock (hq : 1 < q) {v : ℤ} (hc : IsWeilNumber q v c)
    (e : V ≃ₗ[K] K × K)
    (he : ∀ x, e (V.ρ (.ofAdd 1) x) = (c * (e x).1, c * (e x).2 + (e x).1)) :
    Module.finrank K ((weightFunctor q w).obj V) = if w = v then 2 else 0 := by
  have h (x : V) : e (V.ρ (.ofAdd 1) x - c • x) = (0, (e x).1) := by
    rw [map_sub, map_smul, he]
    ext <;> simp
  have h' : (V.ρ (.ofAdd 1) - algebraMap K _ c) ^ 2 = 0 := LinearMap.ext fun x ↦ by
    rw [pow_two]
    exact e.injective ((h _).trans ((congrArg (fun a ↦ (0, Prod.fst a)) (h x)).trans
      (map_zero e).symm))
  classical
  refine (finrank_eq_ite_isWeilNumber w h').trans (if_congr
    ⟨fun h ↦ eq_of_isWeilNumber hq h hc, fun hw ↦ hw ▸ hc⟩ ?_ rfl)
  rw [e.finrank_eq, Module.finrank_prod, Module.finrank_self]

variable {V} in
theorem finrank_eq_zero (hV : IsZero V) : Module.finrank K ((weightFunctor q w).obj V) = 0 :=
  have := (Rep.isZero_iff _ _ _).1 hV
  Module.finrank_zero_of_subsingleton (M := weightEigenspace q w V)

end Representations

variable {k : Type} [Field k] [Fintype k] {F : Type} [Field F] [Algebra k F] [IsAlgClosure k F]
  {ℓ : ℕ} [Fact ℓ.Prime] [NeZero (ℓ : k)] {E : IntermediateField ℚ_[ℓ] (AlgebraicClosure ℚ_[ℓ])}
  [FiniteDimensional ℚ_[ℓ] E] (j w : ℤ)

/-- The power `m` of the half Tate sheaf on the point has cohomology only in degree zero, of weight
`-m`. -/
theorem finrank_basePoint (r : SquareRoot E k) (m : ℤ) :
    Module.finrank (AlgebraicClosure ℚ_[ℓ]) ((RationalComplex.weightCohomology (basePoint k) F E j
      w).obj (rankOneSheaf _ F (r.1 ^ (-m)))) = if j = 0 ∧ w = -m then 1 else 0 := by
  obtain rfl | hj := eq_or_ne j 0
  · obtain ⟨e, he⟩ := hypercohomology.Sanity.exists_equiv_basePoint k F (r.1 ^ (-m))
    exact (finrank_eq_ite w Finite.one_lt_card
      (isWeilNumber_algebraMap_zpow (AlgebraicClosure ℚ_[ℓ]) r.2 (-m)) e he).trans (by simp)
  · exact (finrank_eq_zero _ w (hypercohomology.Sanity.isZero_basePoint k F _ hj)).trans
      (by simp [hj])

variable (k F E) in
/-- The cohomology of the classifying stack of the multiplicative group: one class in every even
degree `j ≥ 0`, of weight `j`. -/
theorem finrank_multiplicativeStack :
    Module.finrank (AlgebraicClosure ℚ_[ℓ]) ((RationalComplex.weightCohomology
      (multiplicativeStack k) F E j w).obj (rankOneSheaf _ F 1)) =
        if 0 ≤ j ∧ Even j ∧ w = j then 1 else 0 := by
  by_cases hj : 0 ≤ j ∧ Even j
  · obtain ⟨n, rfl⟩ : ∃ n : ℕ, j = (2 * n : ℕ) := by
      obtain ⟨m, rfl⟩ := hj.2
      exact ⟨m.toNat, by omega⟩
    obtain ⟨e, he⟩ := hypercohomology.Sanity.exists_equiv_multiplicativeStack k F (E := E) n
    have h := (Edge.isWeilNumber_degreeScalar_iff (K := AlgebraicClosure ℚ_[ℓ])
      (Finite.one_lt_card (α := k)) (v := 2 * n) (a := 2 * n)).2 ⟨even_two_mul _, rfl⟩
    rw [Edge.degreeScalar_two_mul, zpow_natCast] at h
    exact (finrank_eq_ite w Finite.one_lt_card h e he).trans (by simp)
  · refine (finrank_eq_zero _ w (hypercohomology.Sanity.isZero_multiplicativeStack k F ?_)).trans
      (if_neg fun h ↦ hj ⟨h.1, h.2.1⟩).symm
    rwa [← not_le, ← Int.not_even_iff_odd, ← not_and_or]

variable (F E) in
/-- The cohomology of a constant sheaf is the group of the maps from the regular sheaf. -/
theorem finrank_constantSheaf (S : QuotientStack k) [S.IsAlgebraic] (j w : ℤ) :
    Module.finrank (AlgebraicClosure ℚ_[ℓ]) ((RationalComplex.weightCohomology S F E j w).obj
      (rankOneSheaf _ F 1)) = Module.finrank (AlgebraicClosure ℚ_[ℓ])
        ((regularWeightCohomology S F ℓ (AlgebraicClosure ℚ_[ℓ]) j w).obj
          ((DerivedCategory.Plus.singleFunctor _ 0).obj (Charts.constantSheaf F ℓ ∅ 0))) := by
  obtain ⟨e, he⟩ := exists_hypercohomology_rankOneSheaf_equiv (S := S) (F := F) (E := E) 1 j
  exact (e.ofSubmodules _ _ (map_iSup_maxGenEigenspace e
    (LinearMap.ext fun x ↦ (he x).trans (by rw [Units.val_one, map_one, one_smul]; rfl))
      (IsWeilNumber (Nat.card k) w))).finrank_eq

variable (F) in
/-- The maps from the regular sheaf on the stack of the trivial braid. -/
theorem finrank_constantComplex (K : Type) [Field K] [Algebra ℤ_[ℓ] K] [CharZero K] {n : ℕ}
    {w : List (Fin (n - 1) × Bool)} (hw : w = []) (j a : ℤ) :
    Module.finrank K ((regularWeightCohomology _ F ℓ K j (j + a)).obj
      (constantComplex (k := k) w F ℓ)) = if 0 ≤ a ∧ a ≤ j ∧ Even (j - a) then
        n.choose a.toNat * n.multichoose ((j - a) / 2).toNat else 0 := by
  have := IsAlgClosure.isAlgClosed k (K := F)
  have h₀ : wordEdges (k := k) w F ℓ = [] := by
    subst hw
    simp [wordEdges, wordLetters, letterOrder]
  have hX : wordComplex (k := k) w F ℓ =
      (HomologicalComplex.single _ (ComplexShape.up ℤ) 0).obj (constantComplex _ F ℓ) := by
    rw [wordComplex, h₀, Edge.iteratedCone]
  obtain ⟨e₂⟩ := nonempty_cubeHomology_openCube_equiv w k F ℓ K j (-a) (w.countP (·.2) + 0)
  have h₁ := nonempty_homology_wordComplex_equiv w k F ℓ K j (j - -a) 0
  rw [hX] at h₁
  obtain ⟨e₁⟩ := h₁
  have h : Module.finrank K (Soergel.tripleHomology (Soergel.rouquierEK K n w) (- -a)
      (j + -a - 2 * w.countP (·.2)) (w.countP (·.2) + 0 - w.countP (·.2))) =
        if 0 ≤ a ∧ a ≤ j ∧ Even (j - a) then
          n.choose a.toNat * n.multichoose ((j - a) / 2).toNat else 0 := by
    have h₀ : (w.countP (·.2) : ℤ) = 0 := by
      subst hw
      rfl
    rw [neg_neg, ← sub_eq_add_neg, h₀, mul_zero, add_zero, sub_zero, sub_zero]
    subst hw
    have h := finrank_tripleHomology_nil K n j a 0
    rw [toAdd_exponentSum_mk, List.countP_nil, List.length_nil, Nat.cast_zero, mul_zero, sub_zero,
      sub_zero, neg_zero] at h
    exact h.trans (if_congr (by simp) rfl rfl)
  let H := regularWeightCohomology (braidStack w k) F ℓ K j (j - -a)
  rw [← sub_neg_eq_add]
  refine Eq.trans ?_ (e₁.finrank_eq.trans (e₂.finrank_eq.trans h))
  exact ((HomologicalComplex.homologyFunctorSingleIso _ _ 0).symm.app _ ≪≫
    (HomologicalComplex.homologyFunctor _ _ 0).mapIso
      ((HomologicalComplex.singleMapHomologicalComplex H
        (ComplexShape.up ℤ) 0).symm.app _)).toLinearEquiv.finrank_eq

variable (k F E) in
/-- The stack of the trivial braid on `n` strands is a torus of rank `n` with the trivial action of
a torus of rank `n`. The classes of degree `a` of the first torus have the weight `2 * a`. -/
theorem finrank_braidStack_nil (n : ℕ) (j a : ℤ) :
    Module.finrank (AlgebraicClosure ℚ_[ℓ]) ((RationalComplex.weightCohomology
      (braidStack ([] : List (Fin (n - 1) × Bool)) k) F E j (j + a)).obj (rankOneSheaf _ F 1)) =
        if 0 ≤ a ∧ a ≤ j ∧ Even (j - a) then
          n.choose a.toNat * n.multichoose ((j - a) / 2).toNat else 0 :=
  (finrank_constantSheaf F E _ j (j + a)).trans (finrank_constantComplex F _ rfl j a)

variable (k F E) in
/-- On the point there is a sheaf of rank two where the geometric Frobenius automorphism acts by a
Jordan block with the eigenvalue `q`. All of its cohomology has the weight two. -/
theorem exists_finrank_eq_two : ∃ (K : RationalComplex (basePoint k) F E)
    (e : (hypercohomology (basePoint k) F E 0).obj K ≃ₗ[AlgebraicClosure ℚ_[ℓ]]
      AlgebraicClosure ℚ_[ℓ] × AlgebraicClosure ℚ_[ℓ]),
    (∀ x, e (((hypercohomology (basePoint k) F E 0).obj K).ρ (.ofAdd 1) x) =
      (Nat.card k * (e x).1, Nat.card k * (e x).2 + (e x).1)) ∧
      ∀ w, Module.finrank (AlgebraicClosure ℚ_[ℓ])
        ((RationalComplex.weightCohomology (basePoint k) F E 0 w).obj K) =
          if w = 2 then 2 else 0 := by
  let O := IntegerRing E
  let L := AlgebraicClosure ℚ_[ℓ]
  let Q := adicQuotients ℓ O
  let c : Oˣ := Units.map (algebraMap ℤ_[ℓ] O).toMonoidHom (isUnit_natCard k ℓ).unit
  have hc : algebraMap O L c = Nat.card k := by
    change algebraMap O L (algebraMap ℤ_[ℓ] O (Nat.card k)) = _
    simp
  let G : ModuleCat.{0} O ⥤ ModuleCat.{0} O :=
    { obj X := .of O (X × X)
      map f := ModuleCat.ofHom (f.hom.prodMap f.hom) }
  let θ : Aut (Q ⋙ G) := Functor.isoWhiskerLeft Q (NatIso.ofComponents (fun X ↦
    (LinearEquiv.skewProd (.smulOfUnit c) (.smulOfUnit c) (.id : X →ₗ[O] X)).toModuleIso)
      fun f ↦ ModuleCat.hom_ext (LinearMap.ext fun x ↦ Prod.ext (map_smul f.hom c.1 x.1).symm
        ((congrArg (· + _) (map_smul f.hom c.1 x.2).symm).trans (map_add f.hom _ _).symm)))
  have h₀ : IsConstructible ℓ ((Q ⋙ G) ⋙ constantSheaf (basePoint k) F O) := by
    refine Weil.isConstructible_comp_constantSheaf _ _ (fun m ↦ ?_) (fun m ↦ ?_) fun m x ↦ ?_
    · have : Finite (Q.obj (.op m)) := finite_quotient_span_pow ℓ O m
      exact (inferInstance : Finite (Q.obj (.op m) × Q.obj (.op m)))
    · exact (surjective_quotients ℓ m.le_succ).1.prodMap (surjective_quotients ℓ m.le_succ).1
    · refine Prod.ext_iff.trans (((surjective_quotients ℓ m.le_succ).2 x.1).and
        ((surjective_quotients ℓ m.le_succ).2 x.2) |>.trans ⟨?_, ?_⟩)
      · rintro ⟨⟨y, hy⟩, z, hz⟩
        exact ⟨(y, z), Prod.ext hy hz⟩
      · rintro ⟨y, rfl⟩
        exact ⟨⟨y.1, rfl⟩, y.2, rfl⟩
  have h : latticeComplex (basePoint k) F E
      ((DerivedCategory.Plus.singleFunctor _ 0).obj (constantSystem _ F θ)) :=
    ObjectProperty.le_triangEnvelope _ _ (ObjectProperty.prop_map_obj _ _ h₀)
  obtain ⟨i⟩ := hypercohomology.Sanity.nonempty_iso_pushforward _ h
  obtain ⟨e₁, he₁⟩ := hypercohomology.Sanity.exists_equiv_constantSystem k F θ
  let A := ModuleCat.sectionsSubmodule Q
  let e₂ : ModuleCat.sectionsSubmodule (Q ⋙ G) ≃ₗ[O] A × A :=
    { toFun s := (⟨fun m ↦ (s.1 m).1, fun f ↦ congrArg Prod.fst (s.2 f)⟩,
        ⟨fun m ↦ (s.1 m).2, fun f ↦ congrArg Prod.snd (s.2 f)⟩)
      invFun s := ⟨fun m ↦ (s.1.1 m, s.2.1 m), fun f ↦ Prod.ext (s.1.2 f) (s.2.2 f)⟩
      map_add' _ _ := rfl
      map_smul' _ _ := rfl }
  obtain ⟨e₃⟩ : Nonempty (TensorProduct O L A ≃ₗ[L] L) := by
    obtain ⟨i'⟩ := hypercohomology.Sanity.nonempty_iso_pushforward _
      (latticeComplex_rankOne (basePoint k) F (1 : Oˣ))
    obtain ⟨e', -⟩ := hypercohomology.Sanity.exists_equiv_constantSystem k F (scalarAut Q (1 : Oˣ))
    obtain ⟨e'', -⟩ := hypercohomology.Sanity.exists_equiv_basePoint k F (1 : Oˣ)
    exact ⟨(e'.baseChange O L _ _).symm.trans
      ((Representation.equivOfIso i').toLinearEquiv.symm.trans e'')⟩
  let V := (pushforward (basePoint k) F O).obj (constantSystem _ F θ)
  let e₄ : TensorProduct O L V ≃ₗ[L] L × L := ((e₁.trans e₂).baseChange O L _ _).trans
    ((TensorProduct.prodRight O L L A A).trans (e₃.prodCongr e₃))
  have he₄ (x : TensorProduct O L V) : e₄ (LinearMap.baseChange L (V.ρ (.ofAdd 1)) x) =
      (Nat.card k * (e₄ x).1, Nat.card k * (e₄ x).2 + (e₄ x).1) := by
    induction x using TensorProduct.induction_on with
    | zero => simp [Prod.ext_iff]
    | add x y hx hy =>
      rw [map_add, map_add, map_add, hx, hy]
      refine Prod.ext (mul_add _ _ _).symm ?_
      simp only [Prod.snd_add, Prod.fst_add]
      ring
    | tmul l x =>
      have h₁ (a : A) : e₃ (l ⊗ₜ (c.1 • a)) = Nat.card k * e₃ (l ⊗ₜ a) := by
        rw [TensorProduct.tmul_smul, ← hc, ← Algebra.smul_def]
        exact e₃.toLinearMap.map_smul_of_tower c.1 _
      have h₂ : e₂ (e₁ (V.ρ (.ofAdd 1) x)) =
          (c.1 • (e₂ (e₁ x)).1, c.1 • (e₂ (e₁ x)).2 + (e₂ (e₁ x)).1) :=
        Prod.ext (Subtype.ext (funext fun m ↦ congrArg Prod.fst (he₁ x m)))
          (Subtype.ext (funext fun m ↦ congrArg Prod.snd (he₁ x m)))
      refine Prod.ext ((congrArg (fun a : A × A ↦ e₃ (l ⊗ₜ a.1)) h₂).trans (h₁ _))
        ((congrArg (fun a : A × A ↦ e₃ (l ⊗ₜ a.2)) h₂).trans ?_)
      rw [TensorProduct.tmul_add, map_add, h₁]
      rfl
  let f := Representation.equivOfIso i
  let e := f.toLinearEquiv.trans e₄
  have he x : e (((hypercohomology (basePoint k) F E 0).obj _).ρ (.ofAdd 1) x) =
      (Nat.card k * (e x).1, Nat.card k * (e x).2 + (e x).1) :=
    (congrArg e₄ congr($(f.isIntertwining' (.ofAdd 1)) x)).trans (he₄ (f x))
  have h₁ : IsWeilNumber (Nat.card k) 2 (Nat.card k : L) := by
    have := (Edge.isWeilNumber_algebraMap_iff (K := L) (q := Nat.card k) (v := 2)
      (r := Nat.card k) (by exact_mod_cast Nat.card_pos)).2 (zpow_ofNat _ 2).symm
    rwa [map_natCast] at this
  exact ⟨_, e, he, fun w ↦ finrank_eq_ite_of_jordanBlock w Finite.one_lt_card h₁ e he⟩

variable (k F ℓ) in
/-- A sheaf of rank one on the point where the geometric Frobenius automorphism acts by the number
`1 + √2` has cohomology, but no weights. -/
theorem exists_finrank_eq_zero :
    ∃ (E : IntermediateField ℚ_[ℓ] (AlgebraicClosure ℚ_[ℓ])) (_ : FiniteDimensional ℚ_[ℓ] E)
      (u : (IntegerRing E)ˣ), (u : IntegerRing E) ^ 2 = 2 * u + 1 ∧
        Module.finrank (AlgebraicClosure ℚ_[ℓ])
          ((hypercohomology (basePoint k) F E 0).obj (rankOneSheaf _ F u)) = 1 ∧
        ∀ j w, Module.finrank (AlgebraicClosure ℚ_[ℓ]) ((RationalComplex.weightCohomology
          (basePoint k) F E j w).obj (rankOneSheaf _ F u)) = 0 := by
  obtain ⟨E, hE, u, hu⟩ := exists_unit_sq_eq ℓ
  have hu' := congr(algebraMap _ (AlgebraicClosure ℚ_[ℓ]) $hu)
  simp only [map_add, map_mul, map_pow, map_ofNat, map_one] at hu'
  obtain ⟨e, he⟩ := hypercohomology.Sanity.exists_equiv_basePoint k F u
  refine ⟨E, hE, u, hu, e.finrank_eq.trans (Module.finrank_self _), fun j w ↦ ?_⟩
  obtain rfl | hj := eq_or_ne j 0
  · let V := (hypercohomology (basePoint k) F E 0).obj (rankOneSheaf _ F u)
    have h : (V.ρ (.ofAdd 1) - algebraMap (AlgebraicClosure ℚ_[ℓ]) _
        (algebraMap (IntegerRing E) _ u)) ^ 1 = 0 := LinearMap.ext fun x ↦ by
      rw [pow_one, LinearMap.sub_apply, e.injective ((he x).trans (map_smul e _ x).symm)]
      exact sub_self _
    classical
    exact (finrank_eq_ite_isWeilNumber w h).trans (if_neg (not_isWeilNumber_of_sq_eq hu' _ _))
  · exact finrank_eq_zero _ w (hypercohomology.Sanity.isZero_basePoint k F _ hj)

end

end WebsterWilliamson.Weil.RationalComplex.weightCohomology.Sanity
