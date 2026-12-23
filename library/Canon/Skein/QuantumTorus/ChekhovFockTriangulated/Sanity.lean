import Canon.Skein.QuantumTorus.ChekhovFockTriangulated
import Canon.Skein.QuantumTorus.Based

noncomputable section

open Set CombinatorialTriangulation LinearMap.BilinForm

namespace ChekhovFockTriangulatedSanity

variable {R : Type*} [CommRing R]

section Helpers

variable {E : Type*} [AddCommGroup E]

/-- `Z_a Z_b = ω^{(a,b)} Z_{a+b}` in the quantum torus of a lattice. -/
theorem monomial_mul (ω : Rˣ) (B : LinearMap.BilinForm ℤ E) (a b : E) :
    QuantumTorus.monomial R ω B a * QuantumTorus.monomial R ω B b =
      ((ω ^ B a b : Rˣ) : R) • QuantumTorus.monomial R ω B (a + b) := by
  have h := RingQuot.mkAlgHom_rel R (s := fun x y : FreeAlgebra R E =>
    (∃ a b, x = .ι R a * .ι R b ∧ y = algebraMap R _ ↑(ω ^ B a b) * .ι R (a + b)) ∨
      (x = .ι R 0 ∧ y = 1)) (Or.inl ⟨a, b, rfl, rfl⟩)
  rw [map_mul, map_mul, AlgHom.commutes] at h
  rw [Algebra.smul_def]
  exact h

/-- `Z_0 = 1`. -/
theorem monomial_zero (ω : Rˣ) (B : LinearMap.BilinForm ℤ E) :
    QuantumTorus.monomial R ω B 0 = 1 :=
  (RingQuot.mkAlgHom_rel R (s := fun x y : FreeAlgebra R E =>
    (∃ a b, x = .ι R a * .ι R b ∧ y = algebraMap R _ ↑(ω ^ B a b) * .ι R (a + b)) ∨
      (x = .ι R 0 ∧ y = 1)) (Or.inr ⟨rfl, rfl⟩)).trans (map_one _)

/-- A product of monomials is a unit multiple of the monomial of the sum. -/
theorem list_prod_monomial (ω : Rˣ) (B : LinearMap.BilinForm ℤ E) (l : List E) :
    ∃ u : Rˣ, (l.map (QuantumTorus.monomial R ω B)).prod =
      (u : R) • QuantumTorus.monomial R ω B l.sum := by
  induction l with
  | nil => exact ⟨1, by rw [List.map_nil, List.prod_nil, List.sum_nil, monomial_zero, Units.val_one,
      one_smul]⟩
  | cons a l ih =>
    obtain ⟨u, hu⟩ := ih
    refine ⟨ω ^ B a l.sum * u, ?_⟩
    rw [List.map_cons, List.prod_cons, hu, mul_smul_comm, monomial_mul, smul_smul, List.sum_cons,
      Units.val_mul, mul_comm]

/-- The preferred base of the quantum torus is the family of monomials. -/
theorem basis_apply (ω : Rˣ) (B : LinearMap.BilinForm ℤ E) (k : E) :
    QuantumTorus.basis (R := R) ω B k = QuantumTorus.monomial R ω B k := by
  rw [QuantumTorus.basis, Module.Basis.coe_mk]

end Helpers

section Weyl

variable {A : Type*} [Ring A] [Algebra R A]

/-- Test (BW, Elementary Case (2a)): if `Y₁Y₂ = ω^{2a} Y₂Y₁` then `[Y₁Y₂] = ω^a Y₂Y₁`.
Catalogue: qt-def-weyl-quantization-ordering. -/
theorem weylOrder_pair (ω : Rˣ) (a : ℤ) (Y₁ Y₂ : A)
    (h : Y₁ * Y₂ = ((ω ^ (2 * a) : Rˣ) : R) • (Y₂ * Y₁)) :
    weylOrder ω ![Y₁, Y₂] (fun _ _ => a) = ((ω ^ a : Rˣ) : R) • (Y₂ * Y₁) := by
  have hs : (∑ i : Fin 2, ∑ _j ∈ Finset.Ioi i, (a)) = a := by
    simp [Fin.sum_univ_two]
  simp only [weylOrder, Skein.weylOrdering, hs, List.ofFn_succ, List.ofFn_zero, List.prod_cons, List.prod_nil,
    Matrix.cons_val_zero, Matrix.cons_val_succ, mul_one]
  rw [h, smul_smul, ← Units.val_mul, ← zpow_add]
  congr 3
  ring

/-- Permutation invariance for two factors: `[Y₁Y₂] = [Y₂Y₁]`, the swapped pair having `a₁₂ = -a`.
Catalogue: qt-def-weyl-quantization-ordering. -/
theorem weylOrder_swap (ω : Rˣ) (a : ℤ) (Y₁ Y₂ : A)
    (h : Y₁ * Y₂ = ((ω ^ (2 * a) : Rˣ) : R) • (Y₂ * Y₁)) :
    weylOrder ω ![Y₁, Y₂] (fun _ _ => a) = weylOrder ω ![Y₂, Y₁] (fun _ _ => -a) := by
  have hs : (∑ i : Fin 2, ∑ _j ∈ Finset.Ioi i, (-a)) = -a := by
    simp [Fin.sum_univ_two]
  rw [weylOrder_pair ω a Y₁ Y₂ h]
  simp only [weylOrder, Skein.weylOrdering, hs, neg_neg, List.ofFn_succ, List.ofFn_zero, List.prod_cons,
    List.prod_nil, Matrix.cons_val_zero, Matrix.cons_val_succ, mul_one]

/-- Lê's normalization: if `xy = q^k yx` (`q = ω²`) then `[xy] = q^{k/2} yx`.
Catalogue: qt-not-weyl-normalization-weyl-ordering. -/
theorem weylNormalization_eq (ω : Rˣ) (k : ℤ) (x y : A)
    (h : x * y = ((ω ^ (2 * k) : Rˣ) : R) • (y * x)) :
    weylNormalization ω k x y = ((ω ^ k : Rˣ) : R) • (y * x) :=
  weylOrder_pair ω k x y h

/-- Lê's symmetry `[xy] = [yx]`: with `yx = q^{-k} xy`, `[yx]` is taken with exponent `-k`.
Catalogue: qt-not-weyl-normalization-weyl-ordering. -/
theorem weylNormalization_comm (ω : Rˣ) (k : ℤ) (x y : A)
    (h : x * y = ((ω ^ (2 * k) : Rˣ) : R) • (y * x)) :
    weylNormalization ω k x y = weylNormalization ω (-k) y x :=
  weylOrder_swap ω k x y h

end Weyl

section Triangle

/-- BW's relations of `T^q_T`: `X_{i+1} X_i = q² X_i X_{i+1}` (`i + 1` after `i` counter-clockwise,
so `X_{j1} X_{j2} = q² X_{j2} X_{j1}` for `j2` after `j1` clockwise).
Catalogue: qt-def-quantum-torus-of-a-triangle-chekhov-fock-triangle-algebra. -/
theorem triangleAlgebra_rel (q : Rˣ) (i : Fin 3) :
    (QuantumTorus.monomial R q triangleAlgebraForm (Pi.single (i + 1) 1) *
      QuantumTorus.monomial R q triangleAlgebraForm (Pi.single i 1) : TriangleAlgebra R q) =
      ((q : R) ^ 2) • (QuantumTorus.monomial R q triangleAlgebraForm (Pi.single i 1) *
        QuantumTorus.monomial R q triangleAlgebraForm (Pi.single (i + 1) 1)) := by
  have h1 : triangleAlgebraForm (Pi.single (i + 1) 1) (Pi.single i 1) = 1 := by
    fin_cases i <;> simp [triangleAlgebraForm, Fin.sum_univ_three]
  have h2 : triangleAlgebraForm (Pi.single i 1) (Pi.single (i + 1) 1) = -1 := by
    fin_cases i <;> simp [triangleAlgebraForm, Fin.sum_univ_three]
  rw [monomial_mul, monomial_mul, h1, h2, smul_smul]
  congr 1
  · simp [pow_two]
  · congr 1; exact add_comm _ _

end Triangle

section ChekhovFock

variable (Δ : CombinatorialTriangulation)

/-- Agreement: the form `σ_{ee'} = a_{ee'} - a_{e'e}` of `T^q_λ`, the pull-back of `facesForm` along
`k ↦ (k(side T i))`, is minus the (upstream) Weil–Petersson form.
Catalogue: qt-def-chekhov-fock-algebra-of-a-triangulated-punctured-bordered-su. -/
theorem facesForm_pullback :
    Δ.facesForm.compl₁₂ (LinearMap.funLeft ℤ ℤ (Function.uncurry Δ.side))
      (LinearMap.funLeft ℤ ℤ (Function.uncurry Δ.side)) = -Δ.weilPetersson := by
  refine LinearMap.ext fun k => LinearMap.ext fun l => ?_
  simp [facesForm, triangleAlgebraForm, weilPetersson, Finset.sum_sub_distrib]

/-- `facesForm` is alternating. -/
theorem facesForm_self (a : Δ.Face × Fin 3 → ℤ) : Δ.facesForm a a = 0 := by
  simp [facesForm, triangleAlgebraForm, mul_comm]

/-- `facesForm` is antisymmetric. -/
theorem facesForm_swap (a b : Δ.Face × Fin 3 → ℤ) : Δ.facesForm b a = -Δ.facesForm a b := by
  have h := facesForm_self Δ (a + b)
  simp only [map_add, LinearMap.add_apply, facesForm_self] at h
  omega

/-- Characterisation: `X_e X_{e'} = q^{2σ_{ee'}} X_{e'} X_e` in `T^q_λ`, `σ = -weilPetersson`.
Catalogue: qt-def-chekhov-fock-algebra-of-a-triangulated-punctured-bordered-su. -/
theorem edgeMonomial_comm (q : Rˣ) (e e' : Δ.Edge) :
    Δ.edgeMonomial R q e 1 * Δ.edgeMonomial R q e' 1 =
      ((q ^ (2 * (-Δ.weilPetersson) (Pi.single e 1) (Pi.single e' 1)) : Rˣ) : R) •
        (Δ.edgeMonomial R q e' 1 * Δ.edgeMonomial R q e 1) := by
  have hσ := LinearMap.congr_fun₂ (facesForm_pullback Δ) (Pi.single e 1) (Pi.single e' 1)
  rw [LinearMap.compl₁₂_apply] at hσ
  rw [edgeMonomial, edgeMonomial, monomial_mul, monomial_mul, smul_smul, ← Units.val_mul,
    ← zpow_add, facesForm_swap Δ (LinearMap.funLeft ℤ ℤ _ (Pi.single e 1)), hσ,
    add_comm (LinearMap.funLeft ℤ ℤ _ (Pi.single e' 1))]
  congr 3
  ring

/-- Every edge is carried by a side. -/
theorem side_surjective : Function.Surjective (Function.uncurry Δ.side) := fun e => by
  have h := Δ.card_side e
  have hpos : 0 < Nat.card {p : Δ.Face × Fin 3 // Δ.side p.1 p.2 = e} := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h; omega
  obtain ⟨⟨p, hp⟩⟩ := (Nat.card_pos_iff.1 hpos).1
  exact ⟨p, hp⟩

end ChekhovFock

section Mirror

/-- The reflection `i ↦ -1 - i` of the sides of a face (`0 ↔ 2`, `1 ↦ 1`), induced by the
reflection of the ideal triangle swapping `v₁` and `v₂`. -/
def sideReflect (i : Fin 3) : Fin 3 := -1 - i

/-- `sideReflect` is an involution. -/
theorem sideReflect_sideReflect (i : Fin 3) : sideReflect (sideReflect i) = i :=
  sub_sub_cancel _ _

/-- The mirror combinatorics, the same faces and edges with the sides read clockwise. -/
def mirrorTriangulation (Δ : CombinatorialTriangulation) : CombinatorialTriangulation where
  Edge := Δ.Edge
  Face := Δ.Face
  side f i := Δ.side f (sideReflect i)
  card_side e := by
    have h : Nat.card {p : Δ.Face × Fin 3 // Δ.side p.1 (sideReflect p.2) = e} =
        Nat.card {p : Δ.Face × Fin 3 // Δ.side p.1 p.2 = e} :=
      Nat.card_congr ((Equiv.prodCongr (Equiv.refl Δ.Face)
        (Function.Involutive.toPerm _ sideReflect_sideReflect)).subtypeEquiv
          (q := fun p : Δ.Face × Fin 3 => Δ.side p.1 p.2 = e) fun _ => Iff.rfl)
    exact h ▸ Δ.card_side e

/-- The reflection `x ↦ x ∘ (1 2)` of the simplex, swapping `v₁` and `v₂`. -/
def simplexReflect (x : stdSimplex ℝ (Fin 3)) : stdSimplex ℝ (Fin 3) :=
  ⟨x.1 ∘ Equiv.swap 1 2, fun _ => x.2.1 _, by
    rw [← x.2.2]; exact Equiv.sum_comp (Equiv.swap 1 2) x.1⟩

/-- The reflection reverses the sides, `e_i(t) ↦ e_{-1-i}(1 - t)`. -/
theorem simplexReflect_triangleEdge (i : Fin 3) (t : unitInterval) :
    simplexReflect (triangleEdge i t) = triangleEdge (sideReflect i) (unitInterval.symm t) := by
  refine Subtype.ext (funext fun j => ?_)
  simp only [simplexReflect, triangleEdge, ContinuousMap.coe_mk, Function.comp_apply,
    unitInterval.coe_symm_eq, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  fin_cases i <;> fin_cases j <;>
    simp (config := {decide := true}) [sideReflect, Pi.single_apply, Equiv.swap_apply_def]

/-- The reflection is the mirror `(s, t) ↦ (t, s)` of the counter-clockwise disc. -/
theorem simplexReflect_idealTriangleDisc (p : unitInterval × unitInterval) :
    simplexReflect (idealTriangleDisc p).1 = (idealTriangleDisc p.swap).1 := by
  refine Subtype.ext (funext fun j => ?_)
  fin_cases j <;> simp [simplexReflect, idealTriangleDisc, Equiv.swap_apply_def] <;> ring

/-- The reflection of the cut surface, face by face. -/
def cutReflectFun (Δ : CombinatorialTriangulation) (x : Δ.CutSurface) : Δ.CutSurface :=
  ⟨x.1, ⟨simplexReflect x.2.1, fun _ => x.2.2 _⟩⟩

/-- The reflection of the cut surface is an involution. -/
theorem cutReflectFun_involutive (Δ : CombinatorialTriangulation) :
    Function.Involutive (cutReflectFun Δ) := fun _ =>
  Sigma.ext rfl (heq_of_eq (Subtype.ext (Subtype.ext (funext fun _ => by
    simp [cutReflectFun, simplexReflect, Equiv.swap_apply_self]))))

/-- The reflection of the simplex is continuous. -/
theorem continuous_simplexReflect : Continuous simplexReflect := by
  refine Continuous.subtype_mk (continuous_pi fun j => ?_) _
  exact (continuous_apply (Equiv.swap 1 2 j)).comp continuous_subtype_val

/-- The reflection of the cut surface as a homeomorphism. -/
def cutReflect (Δ : CombinatorialTriangulation) : Δ.CutSurface ≃ₜ Δ.CutSurface :=
  have hc : Continuous (cutReflectFun Δ) := continuous_sigma fun _ => continuous_sigmaMk.comp <|
    (continuous_simplexReflect.comp continuous_subtype_val).subtype_mk _
  { toFun := cutReflectFun Δ
    invFun := cutReflectFun Δ
    left_inv := cutReflectFun_involutive Δ
    right_inv := cutReflectFun_involutive Δ
    continuous_toFun := hc
    continuous_invFun := hc }

/-- `EqvGen` is carried along a map sending related points to related points. -/
theorem eqvGen_map {α β : Type*} {r : α → α → Prop} {s : β → β → Prop} (f : α → β)
    (h : ∀ a b, r a b → s (f a) (f b)) {a b : α} (hab : Relation.EqvGen r a b) :
    Relation.EqvGen s (f a) (f b) := by
  induction hab with
  | rel x y hxy => exact .rel _ _ (h _ _ hxy)
  | refl => exact .refl _
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih₁ ih₂ => exact ih₁.trans _ _ _ ih₂

/-- The relation generating the gluing of an ideal realisation of `Δ`. -/
def gluingRel (Δ : CombinatorialTriangulation) (x y : Δ.CutSurface) : Prop :=
  ∃ f g i j t, (f, i) ≠ (g, j) ∧ Δ.side f i = Δ.side g j ∧ x.1 = f ∧
    x.2.1 = triangleEdge i t ∧ y.1 = g ∧ y.2.1 = triangleEdge j (unitInterval.symm t)

/-- The gluing relation of `Δ` read through the reflection is that of the mirror. -/
theorem cutReflect_rel (Δ : CombinatorialTriangulation) (side' : Δ.Face → Fin 3 → Δ.Edge)
    (hside : ∀ f i, side' f (sideReflect i) = Δ.side f i) (x y : Δ.CutSurface)
    (h : ∃ f g i j t, (f, i) ≠ (g, j) ∧ Δ.side f i = Δ.side g j ∧ x.1 = f ∧
      x.2.1 = triangleEdge i t ∧ y.1 = g ∧ y.2.1 = triangleEdge j (unitInterval.symm t)) :
    ∃ f g i j t, (f, i) ≠ (g, j) ∧ side' f i = side' g j ∧ (cutReflectFun Δ x).1 = f ∧
      (cutReflectFun Δ x).2.1 = triangleEdge i t ∧ (cutReflectFun Δ y).1 = g ∧
        (cutReflectFun Δ y).2.1 = triangleEdge j (unitInterval.symm t) := by
  obtain ⟨f, g, i, j, t, hne, hs, hx1, hx2, hy1, hy2⟩ := h
  refine ⟨f, g, sideReflect i, sideReflect j, unitInterval.symm t, fun h => hne ?_,
    by rw [hside, hside, hs], hx1, ?_, hy1, ?_⟩
  · have hfg : f = g := congrArg Prod.fst h
    have h' := congrArg (fun p : Δ.Face × Fin 3 => sideReflect p.2) h
    simp only at h'
    rw [sideReflect_sideReflect, sideReflect_sideReflect] at h'
    rw [hfg, h']
  · change simplexReflect x.2.1 = _; rw [hx2, simplexReflect_triangleEdge]
  · change simplexReflect y.2.1 = _; rw [hy2, simplexReflect_triangleEdge]

/-- The mirror realisation `T ∘ r` of an ideal realisation `T`, `r` the reflection of
every face; its faces are clockwise where those of `T` are counter-clockwise. -/
def mirrorRealization {X : Type*} [TopologicalSpace X] {Δ : CombinatorialTriangulation}
    (T : Δ.IdealRealization X) : (mirrorTriangulation Δ).IdealRealization X where
  toFun := T.toFun.comp (cutReflect Δ : C(Δ.CutSurface, Δ.CutSurface))
  isQuotientMap := T.isQuotientMap.comp (cutReflect Δ).isQuotientMap
  apply_eq_iff x y := by
    change T.toFun (cutReflectFun Δ x) = T.toFun (cutReflectFun Δ y) ↔
      Relation.EqvGen (gluingRel (mirrorTriangulation Δ)) x y
    rw [T.apply_eq_iff]
    change Relation.EqvGen (gluingRel Δ) _ _ ↔ _
    constructor
    · intro h
      have h' := eqvGen_map (r := gluingRel Δ) (s := gluingRel (mirrorTriangulation Δ))
        (cutReflectFun Δ) (cutReflect_rel Δ (mirrorTriangulation Δ).side
          fun f i => congrArg (Δ.side f) (sideReflect_sideReflect i)) h
      rwa [cutReflectFun_involutive Δ x, cutReflectFun_involutive Δ y] at h'
    · exact eqvGen_map (r := gluingRel (mirrorTriangulation Δ)) (s := gluingRel Δ)
        (cutReflectFun Δ) (cutReflect_rel (mirrorTriangulation Δ) Δ.side fun _ _ => rfl)

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {𝓝 : ModelWithCorners ℝ E H} {F : Type*} [TopologicalSpace F] [ChartedSpace H F]
  {S : PuncturedSurface 𝓝 F}

/-- The mirror `⟨mirror Δ, T ∘ r⟩` of an ideal triangulation `⟨Δ, T⟩` of `S`. -/
def mirrorIdealTriangulation (l : S.IdealTriangulation) : S.IdealTriangulation :=
  ⟨mirrorTriangulation l.1, mirrorRealization l.2⟩

/-- A triangulation and its mirror have the same edges in `S`. -/
theorem mirror_edge (l : S.IdealTriangulation) (e : l.1.Edge) :
    (mirrorIdealTriangulation l).2.edge e = l.2.edge e := by
  ext z
  constructor
  · rintro ⟨x, rfl, i, t, hi, hx⟩
    refine ⟨cutReflectFun l.1 x, rfl, sideReflect i, unitInterval.symm t, hi, ?_⟩
    change simplexReflect x.2.1 = _; rw [hx, simplexReflect_triangleEdge]
  · rintro ⟨x, rfl, i, t, hi, hx⟩
    refine ⟨cutReflectFun l.1 x, ?_, sideReflect i, unitInterval.symm t, ?_, ?_⟩
    · exact congrArg l.2.toFun (cutReflectFun_involutive l.1 x)
    · change l.1.side x.1 (sideReflect (sideReflect i)) = e; rw [sideReflect_sideReflect, hi]
    · change simplexReflect x.2.1 = _; rw [hx, simplexReflect_triangleEdge]

/-- The orientation restriction excludes the mirror realisation: the mirror of an ideal
triangulation positive for `o` has the same edges (so `Φ_reindex` with `h = 1` would identify
them, although `σ` changes sign) and is not positive for `o`, with any decoration.
Catalogue: qt-def-quantum-teichm-ller-space. -/
theorem mirror_not_isPositive (o : DiscOrientation S.carrier)
    (l : {t : S.IdealTriangulation //
      (⟨t, fun _ => 0⟩ : S.DecoratedIdealTriangulation).IsPositive o})
    [Nonempty l.1.1.Face] (d : l.1.1.Face → Fin 3) :
    (∀ e : l.1.1.Edge, (mirrorIdealTriangulation l.1).2.edge e = l.1.2.edge e) ∧
      ¬ (⟨mirrorIdealTriangulation l.1, d⟩ : S.DecoratedIdealTriangulation).IsPositive o := by
  refine ⟨mirror_edge l.1, fun h => ?_⟩
  obtain ⟨f⟩ := ‹Nonempty l.1.1.Face›
  have e : (⟨mirrorIdealTriangulation l.1, d⟩ : S.DecoratedIdealTriangulation).faceDisc f =
      ((⟨l.1, fun _ => 0⟩ : S.DecoratedIdealTriangulation).faceDisc f).comp
        ⟨Prod.swap, continuous_swap⟩ := by
    refine ContinuousMap.ext fun p => congrArg l.1.2.toFun (show (cutReflectFun l.1.1
      ⟨f, idealTriangleDisc p⟩ : l.1.1.CutSurface) = ⟨f, idealTriangleDisc p.swap⟩ from
        Sigma.ext rfl (heq_of_eq (Subtype.ext (simplexReflect_idealTriangleDisc p))))
  exact o.swap_notMem _ (l.2 f) (e ▸ h f)

end Mirror

section Lex

variable (Δ : CombinatorialTriangulation) (q : Rˣ) {n : ℕ} (idx : Δ.Edge ≃ Fin n)

/-- For `i < j`, the leading term of `y^{δ_i} + y^{δ_j}` is `y^{δ_i}` (`δ_j <lex δ_i`).
Catalogue: qt-not-lexicographic-order-and-leading-term-on-the-chekhov-fock-alg. -/
theorem isLexLeadingTerm_add [Nontrivial R] {i j : Fin n} (hij : i < j) :
    Δ.IsLexLeadingTerm R q idx
      (Δ.orderedMonomial R q idx (Pi.single i 1) + Δ.orderedMonomial R q idx (Pi.single j 1))
      (Δ.orderedMonomial R q idx (Pi.single i 1)) := by
  refine ⟨1, Pi.single i 1, one_ne_zero, (one_smul _ _).symm, ?_⟩
  rw [add_sub_cancel_left]
  refine Submodule.subset_span ⟨(Pi.single j 1 : Fin n → ℤ), ?_, rfl⟩
  show Pi.Lex (· < ·) (· < ·) (Pi.single j (1 : ℤ)) (Pi.single i (1 : ℤ) : Fin n → ℤ)
  refine ⟨i, fun l hl => ?_, ?_⟩
  · rw [Pi.single_eq_of_ne (hl.trans hij).ne, Pi.single_eq_of_ne hl.ne]
  · show (Pi.single j 1 : Fin n → ℤ) i < (Pi.single i 1 : Fin n → ℤ) i
    rw [Pi.single_eq_of_ne hij.ne, Pi.single_eq_same]; exact one_pos

/-- A monomial `c y^k`, `c ≠ 0`, is its own leading term.
Catalogue: qt-not-lexicographic-order-and-leading-term-on-the-chekhov-fock-alg. -/
theorem isLexLeadingTerm_monomial (c : R) (hc : c ≠ 0) (k : Fin n → ℤ) :
    Δ.IsLexLeadingTerm R q idx (c • Δ.orderedMonomial R q idx k)
      (c • Δ.orderedMonomial R q idx k) :=
  ⟨c, k, hc, rfl, by rw [sub_self]; exact Submodule.zero_mem _⟩

/-- `y^k` is a unit multiple of the basis monomial `Z_{(k ∘ idx) ∘ side}`. -/
theorem orderedMonomial_eq (k : Fin n → ℤ) : ∃ u : Rˣ, Δ.orderedMonomial R q idx k =
    (u : R) • QuantumTorus.basis (R := R) q Δ.facesForm
      (LinearMap.funLeft ℤ ℤ (Function.uncurry Δ.side) (k ∘ idx)) := by
  set L := LinearMap.funLeft ℤ ℤ (Function.uncurry Δ.side)
  have hsum : ∑ i, (Pi.single (idx.symm i) (k i) : Δ.Edge → ℤ) = k ∘ idx := by
    ext e
    simp only [Finset.sum_apply, Pi.single_apply, Function.comp_apply, Equiv.eq_symm_apply,
      Finset.sum_ite_eq, Finset.mem_univ, if_true]
  obtain ⟨u, hu⟩ := list_prod_monomial q Δ.facesForm
    (List.ofFn fun i => L (Pi.single (idx.symm i) (k i)))
  refine ⟨u, ?_⟩
  rw [basis_apply, ← hsum, map_sum, ← List.sum_ofFn, ← hu, List.map_ofFn]
  rfl

/-- The `y^k` are linearly independent. -/
theorem orderedMonomial_linearIndependent :
    LinearIndependent R (Δ.orderedMonomial R q idx) := by
  choose u hu using orderedMonomial_eq (R := R) Δ q idx
  have hinj : Function.Injective fun k : Fin n → ℤ =>
      LinearMap.funLeft ℤ ℤ (Function.uncurry Δ.side) (k ∘ idx) :=
    (LinearMap.funLeft_injective_of_surjective ℤ ℤ _ (side_surjective Δ)).comp
      idx.surjective.injective_comp_right
  have h := ((QuantumTorus.basis (R := R) q Δ.facesForm).linearIndependent.comp _ hinj).units_smul u
  convert h using 1
  funext k
  rw [hu k, Pi.smul_apply', Units.smul_def]
  rfl

/-- `δ_j <lex δ_i` for `i < j`. -/
theorem toLex_single_lt {i j : Fin n} (hij : i < j) :
    toLex (Pi.single j 1 : Fin n → ℤ) < toLex (Pi.single i 1 : Fin n → ℤ) := by
  show Pi.Lex (· < ·) (· < ·) (Pi.single j (1 : ℤ)) (Pi.single i (1 : ℤ) : Fin n → ℤ)
  refine ⟨i, fun l hl => ?_, ?_⟩
  · rw [Pi.single_eq_of_ne (hl.trans hij).ne, Pi.single_eq_of_ne hl.ne]
  · show (Pi.single j 1 : Fin n → ℤ) i < (Pi.single i 1 : Fin n → ℤ) i
    rw [Pi.single_eq_of_ne hij.ne, Pi.single_eq_same]; exact one_pos

/-- Non-instance: for `i < j`, `y^{δ_j}` is not a leading term of `y^{δ_i} + y^{δ_j}`.
Catalogue: qt-not-lexicographic-order-and-leading-term-on-the-chekhov-fock-alg. -/
theorem not_isLexLeadingTerm_add [Nontrivial R] {i j : Fin n} (hij : i < j) :
    ¬ Δ.IsLexLeadingTerm R q idx
      (Δ.orderedMonomial R q idx (Pi.single i 1) + Δ.orderedMonomial R q idx (Pi.single j 1))
      (Δ.orderedMonomial R q idx (Pi.single j 1)) := by
  rintro ⟨c, k, -, hk, hspan⟩
  have hli := orderedMonomial_linearIndependent (R := R) Δ q idx
  obtain rfl : k = Pi.single j 1 := by
    by_contra hne
    refine hli.notMem_span_image (s := {k}) (fun (h : Pi.single j 1 = k) => hne h.symm) ?_
    rw [hk, Set.image_singleton]
    exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _)
  rw [add_sub_cancel_right] at hspan
  exact hli.notMem_span_image (fun (h : toLex (Pi.single i 1 : Fin n → ℤ) <
    toLex (Pi.single j 1 : Fin n → ℤ)) => lt_asymm h (toLex_single_lt hij)) hspan

end Lex

end ChekhovFockTriangulatedSanity
