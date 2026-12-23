/-
Loops about the punctures acting on two linked theta graphs.
-/
import Canon.TuraevViro.ShadowLinkGrowth.Proofs.LinkValue
import Canon.TuraevViro.ShadowLinkGrowth.Proofs.LinkedThetas

/-!
# The loops on two linked theta graphs

In a ribbon category with a vertex family two linked theta graphs have the value `linkedThetas`.
A loop about a puncture is a strand added along a face of the graph, so that graph is an
eigenfunction of the loops, and its eigenvalues are Hopf links with the edges of the other graph.

## Main results

* `TuraevViro.ShadowLink.linkValue_vertex`: the value is `linkedThetas`.
* `TuraevViro.ShadowLink.loopOp_linkedThetas`: the eigenvalues of the loops.
-/

noncomputable section

open CategoryTheory MonoidalCategory Finset
open Canon Canon.StateSum Canon.RobertsDouble

namespace TuraevViro.ShadowLink

universe v u

variable {C : Type u} [Category.{v} C] [Preadditive C] [Linear ℂ C] [MonoidalCategory C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C] [RightRigidCategory C] [BraidedCategory C]
  [RibbonCategory C] [IsFiniteSemisimpleSpherical ℂ C] {r : ℕ} {q : ℂˣ} {J : Colour r → C}
  {x : ∀ a b c, triangleSpace (J a) (J b) (J c)}
  {y : ∀ a b c, dualTriangleSpace (J a) (J b) (J c)} (h : IsVertexFamily q J x y)
include h

/-- An endomorphism of a colour is the scalar of its trace over the dimension. -/
theorem eq_trace_smul_id {a : Colour r} (hw : colorWeight q a.1 ≠ 0) (F : J a ⟶ J a) :
    F = (traceScalar ℂ (J a) F / colorWeight q a.1) • 𝟙 (J a) := by
  have := h.complete.hasScalarEnd a
  obtain ⟨s, rfl⟩ : ∃ s : ℂ, s • 𝟙 (J a) = F := ⟨_, endScalar_smul_id (k := ℂ) F⟩
  rw [map_smul, traceScalar_id, h.qdim_eq, smul_eq_mul, mul_div_cancel_right₀ _ hw]

/-- The trihedral coefficient between two of its reciprocals. -/
theorem triangleInv_mul_traceScalar_vertex (a b c : Colour r) :
    triangleInv r q a.1 b.1 c.1 *
        (triangleInv r q a.1 b.1 c.1 * traceScalar ℂ (J b) (x a b c ≫ y a b c)) =
      triangleInv r q a.1 b.1 c.1 := by
  classical
  rw [h.traceScalar_vertex_comp_eq_ite]
  by_cases hadm : IsAdmissibleTriple r a.1 b.1 c.1
  · rw [if_pos hadm, triangleInv, if_pos hadm, inv_mul_cancel₀ (h.pairing a b c hadm).2, mul_one]
  · rw [triangleInv, if_neg hadm]
    ring

variable {g al be A B Z : C} {xi : g ⟶ al ⊗ be} {yi : al ⊗ be ⟶ g}

/-- The lower edge, resolved. -/
theorem linkValue_resolve_lower {a c : Colour r} (X : J a ⊗ J c ⟶ B ⊗ Z)
    (Y : B ⊗ Z ⟶ J a ⊗ J c) :
    linkValue xi yi X Y = ∑ b, colorWeight q b.1 * triangleInv r q a.1 b.1 c.1 *
      linkValue xi yi (x a b c ≫ X) (Y ≫ y a b c) := by
  conv_lhs => rw [← Category.id_comp X, ← h.sum_smul_covertex_comp_vertex a c,
    Preadditive.sum_comp, linkValue_sum_left]
  refine sum_congr rfl fun b _ => ?_
  rw [Linear.smul_comp, linkValue_smul_left, Category.assoc, linkValue_comp]

/-- The left edge, resolved. -/
theorem linkValue_resolve_left {a c : Colour r} (X : A ⟶ (J a ⊗ J c) ⊗ Z)
    (Y : (J a ⊗ J c) ⊗ Z ⟶ A) :
    linkValue xi yi X Y = ∑ b, colorWeight q b.1 * triangleInv r q a.1 b.1 c.1 *
      linkValue xi yi (X ≫ y a b c ▷ Z) (x a b c ▷ Z ≫ Y) := by
  conv_lhs => rw [← Category.comp_id X, ← id_whiskerRight, ← h.sum_smul_covertex_comp_vertex a c,
    sum_whiskerRight, Preadditive.comp_sum, linkValue_sum_left]
  refine sum_congr rfl fun b _ => ?_
  rw [MonoidalLinear.smul_whiskerRight, Linear.comp_smul, linkValue_smul_left, comp_whiskerRight,
    ← Category.assoc, linkValue_comp_whiskerRight]

/-- The right edge, resolved. -/
theorem linkValue_resolve_right {a c : Colour r} (X : A ⟶ B ⊗ J a ⊗ J c)
    (Y : B ⊗ J a ⊗ J c ⟶ A) :
    linkValue xi yi X Y = ∑ b, colorWeight q b.1 * triangleInv r q a.1 b.1 c.1 *
      linkValue xi yi (X ≫ B ◁ y a b c) (B ◁ x a b c ≫ Y) := by
  conv_lhs => rw [← Category.comp_id X, ← MonoidalCategory.whiskerLeft_id,
    ← h.sum_smul_covertex_comp_vertex a c, whiskerLeft_sum, Preadditive.comp_sum,
    linkValue_sum_left]
  refine sum_congr rfl fun b _ => ?_
  rw [MonoidalLinear.whiskerLeft_smul, Linear.comp_smul, linkValue_smul_left,
    MonoidalCategory.whiskerLeft_comp, ← Category.assoc, linkValue_comp_whiskerLeft]

variable {t : Colour r → ℂ} (ht : ∀ a, (RibbonCategory.twist (J a)).hom = t a • 𝟙 (J a))
include ht

/-- **The value of two linked vertices** is the sum `linkedThetas`. -/
theorem linkValue_vertex (i z : Fin 3 → Colour r) :
    linkValue (x (i 1) (i 0) (i 2)) (y (i 1) (i 0) (i 2))
        (x (z 2) (z 1) (z 0)) (y (z 2) (z 1) (z 0)) =
      linkedThetas q t i z := by
  rw [linkValue, h.traceScalar_eq_sum]
  simp only [Category.assoc]
  unfold linkedThetas
  refine sum_congr rfl fun a _ => ?_
  rw [h.monodromyInv_comp_covertex ht, Linear.comp_smul, Linear.comp_smul, Linear.comp_smul,
    Linear.comp_smul, Linear.comp_smul, Linear.comp_smul, map_smul, smul_eq_mul]
  conv_lhs =>
    rw [← Category.id_comp (encircle (x (i 1) (i 0) (i 2)) (y (i 1) (i 0) (i 2)) (J (z 0))),
      ← h.sum_smul_covertex_comp_vertex (z 0) (i 0)]
  simp only [Preadditive.sum_comp, Linear.smul_comp, whiskerLeft_sum,
    MonoidalLinear.whiskerLeft_smul, Preadditive.comp_sum, Linear.comp_smul, map_sum, map_smul,
    smul_eq_mul, mul_sum, Category.assoc, MonoidalCategory.whiskerLeft_comp]
  refine sum_congr rfl fun c _ => ?_
  have lower : x (z 0) c (i 0) ≫ encircle (x (i 1) (i 0) (i 2)) (y (i 1) (i 0) (i 2)) (J (z 0)) =
      (triangleInv r q (z 0).1 c.1 (i 0).1 * ∑ f : Colour r,
        colorWeight q f.1 * triangleInv r q (z 0).1 f.1 (i 1).1 *
          (t f / (t (z 0) * t (i 1))) * triangleInv r q f.1 c.1 (i 2).1 *
            tetrahedronTerm r q (i 2).1 (i 0).1 (i 1).1 (z 0).1 f.1 c.1 ^ 2) •
        x (z 0) c (i 0) := by
    refine (h.eq_smul_vertex _).trans (congrArg (· • _) (congrArg _ ?_))
    rw [encircle, h.monodromy_eq_sum ht]
    simp only [sum_whiskerRight, Preadditive.sum_comp, Preadditive.comp_sum,
      MonoidalLinear.smul_whiskerRight, Linear.smul_comp, Linear.comp_smul, map_sum, map_smul,
      smul_eq_mul, Category.assoc, comp_whiskerRight]
    refine sum_congr rfl fun f _ => ?_
    have e₁ := h.vertex_recouple_pos (i 2) (i 0) (i 1) (z 0) f c
    have e₂ := h.covertex_recouple_pos (i 2) (i 0) (i 1) (z 0) f c
    rw [reassoc_of% e₁, e₂]
    simp only [Linear.smul_comp, Linear.comp_smul, smul_smul, map_smul, smul_eq_mul]
    have e₃ := triangleInv_mul_traceScalar_vertex h f c (i 2)
    linear_combination colorWeight q f.1 * triangleInv r q (z 0).1 f.1 (i 1).1 *
      (t f / (t (z 0) * t (i 1))) *
        tetrahedronTerm r q (i 2).1 (i 0).1 (i 1).1 (z 0).1 f.1 c.1 ^ 2 * e₃
  have lower' := congrArg (J (z 2) ◁ ·) lower
  simp only [MonoidalCategory.whiskerLeft_comp, MonoidalLinear.whiskerLeft_smul] at lower'
  rw [reassoc_of% lower']
  simp only [Linear.smul_comp, Linear.comp_smul, map_smul, smul_eq_mul]
  have e₁ := h.vertex_recouple_neg (i 0) c (z 0) (z 2) (z 1) a
  have e₂ := h.covertex_recouple_neg (i 0) c (z 0) (z 2) (z 1) a
  rw [reassoc_of% e₁, e₂]
  simp only [Linear.smul_comp, Linear.comp_smul, smul_smul, map_smul, smul_eq_mul, mul_sum,
    sum_mul]
  refine sum_congr rfl fun f _ => ?_
  have e₃ := triangleInv_mul_traceScalar_vertex h (z 2) a c
  linear_combination colorWeight q a.1 * triangleInv r q (z 1).1 a.1 (i 0).1 *
    (t (z 1) * t (i 0) / t a) *
    tetrahedronTerm r q (i 0).1 c.1 (z 0).1 (z 2).1 (z 1).1 a.1 ^ 2 *
    (colorWeight q c.1 * triangleInv r q (z 0).1 c.1 (i 0).1 ^ 2) *
    (colorWeight q f.1 * triangleInv r q (z 0).1 f.1 (i 1).1 * (t f / (t (z 0) * t (i 1))) *
      triangleInv r q f.1 c.1 (i 2).1 *
      tetrahedronTerm r q (i 2).1 (i 0).1 (i 1).1 (z 0).1 f.1 c.1 ^ 2) * e₃

omit h ht in
/-- A multiple of a vertex and of its dual. -/
theorem linkValue_smul_vertex {g al be : C} {xi : g ⟶ al ⊗ be} {yi : al ⊗ be ⟶ g}
    (s : ℂ) (a b c : Colour r) :
    linkValue xi yi (s • x a b c) (s • y a b c) = s ^ 2 * linkValue xi yi (x a b c) (y a b c) := by
  rw [linkValue_smul_left, linkValue_smul_right, sq, mul_assoc]

omit h ht in
/-- A trihedral coefficient kills its own indicator. -/
theorem triangleInv_mul_indicator (p b c : Colour r) [Decidable (triangleInv r q p.1 c.1 b.1 ≠ 0)] :
    triangleInv r q p.1 b.1 c.1 * (if triangleInv r q p.1 c.1 b.1 ≠ 0 then 1 else 0) =
      triangleInv r q p.1 b.1 c.1 := by
  rw [triangleInv_swap_right p.1 b.1]
  split_ifs with h <;> simp_all

omit ht in
/-- A cup of the colour `p` beside a strand, split by the vertices. -/
theorem exists_insert (hr : 2 ≤ r) (hz : ∀ d : ℕ, 0 < d → d < r → Canon.qInt q d ≠ 0)
    (ι : J zeroColour ≅ 𝟙_ C) (p d : Colour r) :
    ∃ s s' : ℂ, s * s' = 1 ∧ ∀ c : Colour r,
      (λ_ (J d)).inv ≫ (ι.inv ≫ x p zeroColour p) ▷ J d ≫ (α_ (J p) (J p) (J d)).hom ≫
          J p ◁ y p c d =
        (s * if triangleInv r q p.1 d.1 c.1 ≠ 0 then 1 else 0) • x p d c ∧
      J p ◁ x p c d ≫ (α_ (J p) (J p) (J d)).inv ≫ (y p zeroColour p ≫ ι.hom) ▷ J d ≫
          (λ_ (J d)).hom =
        (s' * if triangleInv r q p.1 d.1 c.1 ≠ 0 then 1 else 0) • y p d c := by
  obtain ⟨s, hs⟩ : ∃ s : ℂ, (λ_ (J d)).inv ≫ ι.inv ▷ J d = s • x zeroColour d d :=
    ⟨_, h.eq_smul_vertex _⟩
  obtain ⟨s', hs'⟩ : ∃ s' : ℂ, ι.hom ▷ J d ≫ (λ_ (J d)).hom = s' • y zeroColour d d :=
    ⟨_, h.eq_smul_covertex _⟩
  have hw := colorWeight_ne_zero hr hz d
  refine ⟨s, s', ?_, fun c => ?_⟩
  · have e : ((λ_ (J d)).inv ≫ ι.inv ▷ J d) ≫ ι.hom ▷ J d ≫ (λ_ (J d)).hom = 𝟙 (J d) := by
      simp
    rw [hs, hs', Linear.smul_comp, Linear.comp_smul, smul_smul] at e
    have ht := congrArg (traceScalar ℂ (J d)) e
    rw [map_smul, traceScalar_id, h.qdim_eq, smul_eq_mul] at ht
    have h0 := triangleInv_mul_traceScalar_vertex h zeroColour d d
    rw [zeroColour_val, triangleInv_zero hr hz, if_pos rfl] at h0
    field_simp at h0
    rw [h0] at ht
    exact (mul_eq_right₀ hw).1 ht
  have ind : triangleInv r q p.1 d.1 c.1 *
      tetrahedronTerm r q d.1 c.1 p.1 p.1 0 d.1 =
        if triangleInv r q p.1 d.1 c.1 ≠ 0 then 1 else 0 := by
    rw [tetrahedronTerm_turn, tetrahedronTerm_swap12, tetrahedronTerm_turn]
    exact triangleInv_mul_tetrahedronTerm_zero hr hz p d c
  rw [← ind]
  have e₁ := h.vertex_recouple_neg d c p p zeroColour d
  have e₂ := h.covertex_recouple_neg d c p p zeroColour d
  simp only [zeroColour_val] at e₁ e₂
  constructor
  · rw [comp_whiskerRight, Category.assoc, reassoc_of% hs, Linear.smul_comp, e₁, smul_smul]
  · rw [comp_whiskerRight, Category.assoc, hs']
    simp only [Linear.comp_smul]
    rw [e₂, smul_smul]

/-- The trace of the inverse double braiding is the Hopf link of the inverse twists. -/
theorem traceScalar_monodromyInv_eq_hopfSum (a c : Colour r) :
    traceScalar ℂ _ (monodromyInv (J a) (J c)) = hopfSum q t⁻¹ a c := by
  classical
  rw [h.traceScalar_monodromyInv ht, hopfSum]
  refine sum_congr rfl fun b _ => ?_
  rw [h.traceScalar_vertex_comp_eq_ite]
  split_ifs with hadm
  · rw [triangleInv, if_pos hadm]
    have := (h.pairing a b c hadm).2
    simp only [Pi.inv_apply]
    field_simp
  · simp

omit h ht in
open Classical in
/-- The Hopf link is symmetric. -/
theorem hopfSum_comm (u : Colour r → ℂ) (a c : Colour r) : hopfSum q u a c = hopfSum q u c a := by
  refine sum_congr rfl fun b _ => ?_
  rw [mul_comm (u a) (u c)]
  refine if_congr ⟨fun h => ?_, fun h => ?_⟩ rfl rfl <;>
    (simp only [IsAdmissibleTriple, Nat.even_iff] at h ⊢; omega)

/-- A strand circling `d` from the left. -/
theorem leftPartialTrace_monodromyInv (p d : Colour r) (hw : colorWeight q d.1 ≠ 0) :
    leftPartialTrace (J p) (monodromyInv (J p) (J d)) =
      (hopfSum q t⁻¹ d p / colorWeight q d.1) • 𝟙 (J d) := by
  refine (eq_trace_smul_id h hw _).trans ?_
  rw [← traceScalar_tensor_left, traceScalar_monodromyInv_eq_hopfSum h ht, hopfSum_comm]

/-- A strand circling `d` from the right. -/
theorem rightPartialTrace_monodromyInv (p d : Colour r) (hw : colorWeight q d.1 ≠ 0) :
    rightPartialTrace (J p) (monodromyInv (J d) (J p)) =
      (hopfSum q t⁻¹ d p / colorWeight q d.1) • 𝟙 (J d) := by
  refine (eq_trace_smul_id h hw _).trans ?_
  rw [← traceScalar_tensor_right, traceScalar_monodromyInv_eq_hopfSum h ht]

/-- An inserted strand circling `d`. -/
theorem insert_monodromy (hr : 2 ≤ r) (hz : ∀ m : ℕ, 0 < m → m < r → Canon.qInt q m ≠ 0)
    (ι : J zeroColour ≅ 𝟙_ C) (p d : Colour r) :
    (λ_ (J d)).inv ≫ (ι.inv ≫ x p zeroColour p) ▷ J d ≫ (α_ (J p) (J p) (J d)).hom ≫
        J p ◁ ((β_ (J p) (J d)).hom ≫ (β_ (J d) (J p)).hom) ≫ (α_ (J p) (J p) (J d)).inv ≫
          (y p zeroColour p ≫ ι.hom) ▷ J d ≫ (λ_ (J d)).hom =
      (hopfSum q t d p / colorWeight q d.1) • 𝟙 (J d) := by
  obtain ⟨s, s', hss, hins⟩ := exists_insert h hr hz ι p d
  refine (eq_trace_smul_id h (colorWeight_ne_zero hr hz d) _).trans ?_
  congr 2
  rw [h.monodromy_eq_sum ht, hopfSum_comm, hopfSum]
  simp only [whiskerLeft_sum, MonoidalLinear.whiskerLeft_smul, MonoidalCategory.whiskerLeft_comp,
    Preadditive.sum_comp, Preadditive.comp_sum, Linear.smul_comp, Linear.comp_smul, map_sum,
    map_smul, smul_eq_mul, Category.assoc]
  refine sum_congr rfl fun e _ => ?_
  rw [(hins e).2, reassoc_of% (hins e).1]
  simp only [Linear.smul_comp, Linear.comp_smul, map_smul, smul_eq_mul]
  rw [triangleInv_swap_right p.1 e.1, triangleInv]
  by_cases hadm : IsAdmissibleTriple r p.1 d.1 e.1
  · have hne := (h.pairing p d e hadm).2
    have hadm' : IsAdmissibleTriple r p.1 e.1 d.1 := by
      simp only [IsAdmissibleTriple, Nat.even_iff] at hadm ⊢
      omega
    rw [h.traceScalar_vertex_comp hadm, if_pos hadm, if_pos hadm', if_pos (inv_ne_zero hne)]
    calc _ = colorWeight q e.1 * (t e / (t p * t d)) * (s * s') *
          ((thetaCoefficient q p.1 d.1 e.1)⁻¹ * thetaCoefficient q p.1 d.1 e.1) := by ring
      _ = _ := by rw [hss, inv_mul_cancel₀ hne, mul_one, mul_one]
  · have hadm' : ¬IsAdmissibleTriple r p.1 e.1 d.1 := fun h' => hadm (by
      simp only [IsAdmissibleTriple, Nat.even_iff] at h' ⊢
      omega)
    rw [if_neg hadm, if_neg hadm']
    simp

omit h ht in
/-- The entries of a triple with two replaced, at each place. -/
theorem update_triple (z : Fin 3 → Colour r) (b c : Colour r) :
    Function.update (Function.update z 1 b) 2 c = ![z 0, b, c] ∧
      Function.update (Function.update z 2 b) 0 c = ![c, z 1, b] ∧
      Function.update (Function.update z 0 b) 1 c = ![b, c, z 2] := by
  refine ⟨?_, ?_, ?_⟩ <;> funext n <;> fin_cases n <;> simp

/-- **A strand on the left face.** -/
theorem loopOp_linkedThetas_zero (hr : 2 ≤ r)
    (hz : ∀ m : ℕ, 0 < m → m < r → Canon.qInt q m ≠ 0) (p : Colour r) (i z : Fin 3 → Colour r) :
    loopOp q 0 p (linkedThetas q t i) z =
      hopfSum q t⁻¹ (i 0) p / colorWeight q (i 0).1 * linkedThetas q t i z := by
  conv_rhs => rw [← linkValue_vertex h ht, ← linkValue_whiskerLeft _ _ _
    (leftPartialTrace_monodromyInv h ht p (i 0) (colorWeight_ne_zero hr hz _)),
    linkValue_resolve_lower h]
  simp only [loopOp, zero_add, (update_triple z _ _).1]
  refine sum_congr rfl fun b _ => ?_
  rw [linkValue_resolve_left h, mul_sum]
  refine sum_congr rfl fun c _ => ?_
  have e₁ := h.vertex_recouple_pos (z 0) (z 1) (z 2) p c b
  have e₂ := h.covertex_recouple_pos (z 0) (z 1) (z 2) p c b
  simp only [Category.assoc]
  rw [e₁, e₂, linkValue_smul_vertex]
  have e := linkValue_vertex h ht i ![z 0, b, c]
  simp only [Matrix.cons_val] at e
  rw [e, triangleInv_reverse p.1 b.1, triangleInv_reverse p.1 c.1, triangleInv_reverse c.1 b.1]
  ring

/-- **A strand on the middle face.** -/
theorem loopOp_linkedThetas_one (hr : 2 ≤ r)
    (hz : ∀ m : ℕ, 0 < m → m < r → Canon.qInt q m ≠ 0) (ι : J zeroColour ≅ 𝟙_ C) (p : Colour r)
    (i z : Fin 3 → Colour r) :
    loopOp q 1 p (linkedThetas q t i) z =
      hopfSum q t (i 1) p / colorWeight q (i 1).1 * linkedThetas q t i z := by
  obtain ⟨s, s', hss, hins⟩ := exists_insert h hr hz ι p (z 0)
  conv_rhs => rw [← linkValue_vertex h ht, ← linkValue_insert _ _ _ _
    (insert_monodromy h ht hr hz ι p (i 1)), linkValue_resolve_left h]
  simp only [loopOp, Fin.reduceAdd, (update_triple z _ _).2.1]
  refine sum_congr rfl fun b _ => ?_
  rw [linkValue_resolve_right h, mul_sum]
  refine sum_congr rfl fun c _ => ?_
  have e₁ := h.vertex_recouple_pos c (z 0) p (z 2) b (z 1)
  have e₂ := h.covertex_recouple_pos c (z 0) p (z 2) b (z 1)
  obtain ⟨h₁, h₂⟩ := hins c
  simp only [Category.assoc] at *
  rw [← whisker_exchange, ← associator_inv_naturality_right_assoc,
    ← MonoidalCategory.whiskerLeft_comp_assoc,
    whisker_exchange_assoc, associator_naturality_right_assoc,
    ← MonoidalCategory.whiskerLeft_comp_assoc]
  simp only [Category.assoc]
  rw [h₁, h₂]
  simp only [MonoidalLinear.whiskerLeft_smul, Linear.smul_comp, Linear.comp_smul,
    linkValue_smul_left, linkValue_smul_right]
  rw [e₁, e₂, linkValue_smul_vertex]
  have e := linkValue_vertex h ht i ![c, z 1, b]
  simp only [Matrix.cons_val] at e
  rw [e, tetrahedronTerm_turn c.1, tetrahedronTerm_swap12 (z 2).1,
    tetrahedronTerm_swap01 (z 0).1, tetrahedronTerm_swap12 (z 0).1,
    tetrahedronTerm_swap01 (z 1).1 (z 0).1, triangleInv_swap b.1 (z 1).1,
    triangleInv_reverse (z 0).1 c.1]
  have hind := triangleInv_mul_indicator (q := q) p c (z 0)
  linear_combination (-colorWeight q b.1 * triangleInv r q (z 2).1 b.1 p.1 * colorWeight q c.1 *
      triangleInv r q (z 1).1 b.1 c.1 ^ 2 *
      tetrahedronTerm r q (z 1).1 (z 2).1 (z 0).1 p.1 c.1 b.1 ^ 2 *
      linkedThetas q t i ![c, z 1, b]) *
    ((triangleInv r q p.1 c.1 (z 0).1 *
      (if triangleInv r q p.1 (z 0).1 c.1 ≠ 0 then 1 else 0) ^ 2) * hss +
      ((if triangleInv r q p.1 (z 0).1 c.1 ≠ 0 then 1 else 0) + 1) * hind)

/-- **A strand on the right face.** -/
theorem loopOp_linkedThetas_two (hr : 2 ≤ r)
    (hz : ∀ m : ℕ, 0 < m → m < r → Canon.qInt q m ≠ 0) (p : Colour r) (i z : Fin 3 → Colour r) :
    loopOp q 2 p (linkedThetas q t i) z =
      hopfSum q t⁻¹ (i 2) p / colorWeight q (i 2).1 * linkedThetas q t i z := by
  conv_rhs => rw [← linkValue_vertex h ht, ← linkValue_whiskerRight _ _ _
    (rightPartialTrace_monodromyInv h ht p (i 2) (colorWeight_ne_zero hr hz _)),
    linkValue_resolve_lower h]
  simp only [loopOp, Fin.reduceAdd, (update_triple z _ _).2.2]
  rw [sum_comm]
  refine sum_congr rfl fun c _ => ?_
  rw [linkValue_resolve_right h, mul_sum]
  refine sum_congr rfl fun b _ => ?_
  have e₁ := h.vertex_recouple_neg p b (z 0) (z 2) (z 1) c
  have e₂ := h.covertex_recouple_neg p b (z 0) (z 2) (z 1) c
  simp only [Category.assoc]
  rw [e₁, e₂, linkValue_smul_vertex]
  have e := linkValue_vertex h ht i ![b, c, z 2]
  simp only [Matrix.cons_val] at e
  rw [e, tetrahedronTerm_turn p.1, tetrahedronTerm_swap23 (z 2).1,
    triangleInv_swap_right (z 2).1 c.1]
  ring

/-- **The loops on the linked graphs**: the eigenvalues are Hopf links with the other graph. -/
theorem loopOp_linkedThetas (hr : 2 ≤ r)
    (hz : ∀ m : ℕ, 0 < m → m < r → Canon.qInt q m ≠ 0) (ι : J zeroColour ≅ 𝟙_ C) (j : Fin 3)
    (p : Colour r) (i : Fin 3 → Colour r) :
    loopOp q j p (linkedThetas q t i) =
      (hopfSum q (![t⁻¹, t, t⁻¹] j) (i j) p / colorWeight q (i j).1) • linkedThetas q t i := by
  funext z
  fin_cases j
  · exact loopOp_linkedThetas_zero h ht hr hz p i z
  · exact loopOp_linkedThetas_one h ht hr hz ι p i z
  · exact loopOp_linkedThetas_two h ht hr hz p i z

end TuraevViro.ShadowLink

end
