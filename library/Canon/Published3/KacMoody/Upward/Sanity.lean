/-
Tests for the quiver Hecke algebras as 2-morphisms between upward strands.
-/
import Canon.KacMoody.Grading
import Canon.KacMoody.HalfDecategorification
import Canon.KacMoody.StandardDatum
import Canon.Lemmas.KacMoody.TwoColour
import Canon.Published3.KacMoody.BubblePolynomial.Sanity
import Canon.Published3.KacMoody.Upward
import Canon.QuantumGroup.IdempotentedSln

/-!
# Tests for `Published3.KacMoody.upwardFunctor` and `Published3.KacMoody.upward`
-/

namespace Published3.KacMoody

universe u v w w'

open CategoryTheory _root_.KacMoody PresentedBicategory Bicategory

section Functor

variable {I : Type u} {X : Type v} [AddCommGroup X] {k : Type w} [CommRing k] {α : I → X}
  {h : I → X →+ ℤ} {P Q : I → I → MvPolynomial (Fin 2) k} {c : X → I → kˣ}
  [Fact (IsBubbleCompatible α h Q c)] {a : I → kˣ} {b : I → I → kˣ} (hab : IsRescaling a b P Q)
  (hdiag : ∀ s, Q s s = 0) (hsymm : ∀ s t, Q t s = MvPolynomial.rename (Equiv.swap 0 1) (Q s t))
  {lam : X} {ν : Multiset I}

/-- The functor in terms of the classes of diagrams. -/
theorem upwardFunctor_eq : upwardFunctor α h c lam hab hdiag hsymm ν =
    rescaledStrands α h c lam ν hab hdiag hsymm :=
  (existsUnique_isUpward hab hdiag hsymm).unique (isUpward_upwardFunctor hab hdiag hsymm)
    (isUpward_rescaledStrands hab hdiag hsymm)

/-- The word of the image of a sequence. -/
theorem upwardFunctor_obj_val (i : ObjectProperty.FullSubcategory
      fun f : B.obj k P ⟶ B.obj k P => (f.1 : Multiset I) = ν) :
    ((upwardFunctor α h c lam hab hdiag hsymm ν).obj i).1 = upWord i.obj.1 := by
  rw [upwardFunctor_eq]
  rfl

/-- A sequence with one strand goes to the generating 1-morphism. -/
theorem upwardFunctor_obj_E (s : I) (hs : ((B.E k P s).1 : Multiset I) = ν) :
    (upwardFunctor α h c lam hab hdiag hsymm ν).obj ⟨B.E k P s, hs⟩ ≍
      U.E k α h Q c s lam (lam + α s) rfl :=
  hom_heq (by rw [← hs]; simp [B.E, B.word, halfWord]) (upwardFunctor_obj_val hab hdiag hsymm _)

/-- The dot on one strand goes to a multiple of the dot on the upward strand. -/
theorem upwardFunctor_map_dot (s : I) (hs : ((B.E k P s).1 : Multiset I) = ν) :
    (upwardFunctor α h c lam hab hdiag hsymm ν).map (ObjectProperty.homMk (B.dot k P s) :
        (⟨B.E k P s, hs⟩ : ObjectProperty.FullSubcategory _) ⟶ ⟨B.E k P s, hs⟩) ≍
      (a s : k) • U.dot k α h Q c s lam := by
  rw [upwardFunctor_eq, U.dot_eq_cell]
  exact cell_heq (f := (rescaledStrands α h c lam ν hab hdiag hsymm).obj ⟨B.E k P s, hs⟩)
    (g := (rescaledStrands α h c lam ν hab hdiag hsymm).obj ⟨B.E k P s, hs⟩)
    (f' := U.E k α h Q c s lam (lam + α s) rfl) (g' := U.E k α h Q c s lam (lam + α s) rfl)
    (m := halfUp k α lam (rescale (HalfGen.unit a b) (halfDot k [] s [])))
    (m' := (a s : k) • gen k α lam [] (Gen.dot s) [])
    (by rw [← hs]; simp [B.E, B.word, halfWord]) rfl rfl (by simp [rescale_halfDot])

/-- The crossing of two strands goes to a multiple of the crossing of the upward strands. -/
theorem upwardFunctor_map_cross (s t : I) (hs : ((B.E k P t ≫ B.E k P s).1 : Multiset I) = ν)
    (ht : ((B.E k P s ≫ B.E k P t).1 : Multiset I) = ν) :
    (upwardFunctor α h c lam hab hdiag hsymm ν).map (ObjectProperty.homMk (B.cross k P s t) :
        (⟨B.E k P t ≫ B.E k P s, hs⟩ : ObjectProperty.FullSubcategory _) ⟶
          ⟨B.E k P s ≫ B.E k P t, ht⟩) ≍
      (b s t : k) • U.cross k α h Q c s t lam := by
  rw [upwardFunctor_eq, U.cross_eq_cell]
  refine cell_heq
    (f := (rescaledStrands α h c lam ν hab hdiag hsymm).obj ⟨B.E k P t ≫ B.E k P s, hs⟩)
    (g := (rescaledStrands α h c lam ν hab hdiag hsymm).obj ⟨B.E k P s ≫ B.E k P t, ht⟩)
    (f' := U.E k α h Q c t lam _ rfl ≫ U.E k α h Q c s _ _ rfl)
    (g' := (U.E k α h Q c s lam _ rfl ≫ U.E k α h Q c t _ _ rfl) ≫
      eqToHom (congrArg (U.obj k α h Q c) (add_right_comm lam (α s) (α t))))
    (m := halfUp k α lam (rescale (HalfGen.unit a b) (halfCross k [] s t [])))
    (m' := (b s t : k) • gen k α lam [] (Gen.cross s t) []) ?_ rfl ?_
    (by simp [rescale_halfCross])
  · rw [← hs]
    change lam + (Multiset.map α ([s, t] : List I)).sum = _
    simp [add_comm (α s), add_assoc]
  · exact (congrArg (· ++ [(1, t), (1, s)]) (eqToHom_val _)).symm

/-- The functor is graded: the degree of a diagram of `R(ν)` is the degree of its image. -/
theorem upwardFunctor_mem_deg (C : QuantumGroup.CartanDatum I)
    (hα : ∀ i j, h i (α j) = C.cartan i j)
    (hP : ∀ i j, i ≠ j → MvPolynomial.IsWeightedHomogeneous ![C.pairing i i, C.pairing j j]
      (P i j) (-(2 * C.pairing i j)))
    (hQ : ∀ i j, i ≠ j → MvPolynomial.IsWeightedHomogeneous ![C.pairing i i, C.pairing j j]
      (Q i j) (-(2 * C.pairing i j))) {i j : ObjectProperty.FullSubcategory
        fun f : B.obj k P ⟶ B.obj k P => (f.1 : Multiset I) = ν} {d : i ⟶ j} {n : ℤ}
    (hd : d.hom ∈ (B.grading k P C hP).deg i.obj j.obj n) :
    (upwardFunctor α h c lam hab hdiag hsymm ν).map d ∈
      (U.grading k α h Q c C hα hdiag hQ).deg ((upwardFunctor α h c lam hab hdiag hsymm ν).obj i)
        ((upwardFunctor α h c lam hab hdiag hsymm ν).obj j) n := by
  rw [upwardFunctor_eq]
  exact upHom₂_mem_degree hdiag hsymm (fun _ _ _ => Set.subset_union_left) C h _ lam
    ((rescaling_halfRel hab.1 hab.2).homMap_mem_degree hd)

end Functor

section TwoColour

/-- In the tensor product of the two-dimensional representations of `sl₂ × sl₂`, in which the
crossing of strands of different colours `i` and `j` is `s_ij`, the image of the crossing of `R(ν)`
has the value `b_ij s_ij`. -/
theorem characterU_upwardFunctor_cross {k : Type w} [Field k] (ξ : Bool → k) (s : Bool → Bool → k)
    (hs : s false true * s true false = 1) {a : Bool → kˣ} {b : Bool → Bool → kˣ}
    {P : Bool → Bool → MvPolynomial (Fin 2) k} (hab : IsRescaling a b P (TwoColour.Q 1))
    (hdiag : ∀ i, TwoColour.Q (1 : k) i i = 0) (hsymm : ∀ i j, TwoColour.Q (1 : k) j i =
      MvPolynomial.rename (Equiv.swap 0 1) (TwoColour.Q 1 i j)) {i j : Bool} (hij : i ≠ j)
    {ν : Multiset Bool} (hi : ((B.E k P j ≫ B.E k P i).1 : Multiset Bool) = ν)
    (hj : ((B.E k P i ≫ B.E k P j).1 : Multiset Bool) = ν) :
    TwoColour.characterU ξ s 1 hs (fun _ _ => 1) (by simp) _ _
        ((upwardFunctor TwoColour.root TwoColour.coroot (fun _ _ => 1) (-1, -1) hab hdiag hsymm
          ν).map (ObjectProperty.homMk (B.cross k P i j) :
            (⟨B.E k P j ≫ B.E k P i, hi⟩ : ObjectProperty.FullSubcategory _) ⟶
              ⟨B.E k P i ≫ B.E k P j, hj⟩)) = b i j * s i j := by
  rw [upwardFunctor_eq]
  refine (character_cell (TwoColour.charHom_U ξ s 1 hs (fun _ _ => 1) (by simp))
    (TwoColour.supported_EE i j hij) (TwoColour.supported_EE j i hij.symm) _).trans
    (?_ : charHom _ _ _ _ _ _ (halfUp k TwoColour.root (-1, -1)
      (rescale (HalfGen.unit a b) (halfCross k [] i j []))) = _)
  revert hij
  cases i <;> cases j <;> simp [rescale_halfCross, U.obj, PresentedBicategory.as,
    PresentedBicategory.mk, gen, layerVal, Gen.dom, Gen.cod, Gen.cross, act, TwoColour.root,
    TwoColour.support, TwoColour.val]

end TwoColour

section SpecialLinear

open QuantumGroup.Udot in
/-- The matrix of the signed relations (4.11) and (4.14) for the graph of `sl_n`, with its edges
oriented from `i` to `i + 1`. -/
noncomputable def signedDatum (k : Type w) [CommRing k] (n : ℕ) (i j : Fin (n - 1)) :
    MvPolynomial (Fin 2) k :=
  if i = j then 0 else if (slnDatum n).cartan i j = 0 then 1 else
    MvPolynomial.C (((i : ℤ) - (j : ℤ) : ℤ) : k) * (MvPolynomial.X 0 - MvPolynomial.X 1)

/-- The signed matrix is zero on the diagonal. -/
theorem signedDatum_self (k : Type w) [CommRing k] (n : ℕ) (i : Fin (n - 1)) :
    signedDatum k n i i = 0 :=
  if_pos rfl

open QuantumGroup.Udot in
/-- Exchanging the colours in the signed matrix exchanges the variables. -/
theorem signedDatum_symm (k : Type w) [CommRing k] (n : ℕ) (i j : Fin (n - 1)) :
    signedDatum k n j i = MvPolynomial.rename (Equiv.swap 0 1) (signedDatum k n i j) := by
  have hd (i : Fin (n - 1)) : ((slnDatum n).d i : ℤ) ≠ 0 := by
    exact_mod_cast ((slnDatum n).d_pos i).ne'
  have h : (slnDatum n).cartan j i = 0 ↔ (slnDatum n).cartan i j = 0 := by
    rw [← mul_eq_zero_iff_left (hd j), (slnDatum n).symm, mul_eq_zero_iff_left (hd i)]
  unfold signedDatum
  by_cases hij : i = j
  · simp [hij]
  by_cases hc : (slnDatum n).cartan i j = 0
  · rw [if_neg (Ne.symm hij), if_neg hij, if_pos hc, if_pos (h.2 hc), map_one]
  · rw [if_neg (Ne.symm hij), if_neg hij, if_neg hc, if_neg (mt h.1 hc)]
    simp
    ring

open QuantumGroup.Udot in
/-- The signs of the source for `sl_n` turn the relations of `R(ν)` into the signed relations; the
vertex `i` of `Fin (n - 1)` is the vertex `i + 1` of the source. -/
theorem isRescaling_sln (k : Type w) [CommRing k] (n : ℕ) :
    IsRescaling (fun i : Fin (n - 1) => (-1) ^ (i + 1 : ℕ))
      (fun i j => if j = i ∨ (j : ℕ) = i + 1 then (-1) ^ (j + 1 : ℕ) else 1)
      (standardDatum k (slnDatum n)) (signedDatum k n) := by
  have hsq (m : ℕ) : ((-1) ^ m * (-1) ^ m : kˣ) = 1 := by rw [← mul_pow]; simp
  refine ⟨fun i => ?_, fun i j hij => ?_⟩
  · dsimp only
    rw [if_pos (Or.inl rfl), hsq]
  · have hc : (slnDatum n).cartan i j = if (i : ℕ) + 1 = j ∨ (j : ℕ) + 1 = i then -1 else 0 :=
      if_neg hij
    have hc' : (slnDatum n).cartan j i = if (j : ℕ) + 1 = i ∨ (i : ℕ) + 1 = j then -1 else 0 :=
      if_neg hij.symm
    rw [standardDatum, signedDatum, if_neg hij, if_neg hij]
    dsimp only
    have hm : ¬(-1 : ℤ) = 0 := by decide
    by_cases h1 : (i : ℕ) + 1 = j
    · have h2 : ¬(i = j ∨ (i : ℕ) = j + 1) := fun h => h.elim hij (by omega)
      rw [hc, hc', if_pos (Or.inl h1), if_pos (Or.inr h1), if_neg hm, if_neg hm,
        if_pos (Or.inr h1.symm), if_neg h2, ← h1]
      simp [pow_succ]
      ring
    by_cases h2 : (j : ℕ) + 1 = i
    · have h3 : ¬(j = i ∨ (j : ℕ) = i + 1) := fun h => h.elim hij.symm (by omega)
      rw [hc, hc', if_pos (Or.inr h2), if_pos (Or.inl h2), if_neg hm, if_neg hm,
        if_neg h3, if_pos (Or.inr h2.symm), ← h2]
      simp [pow_succ]
      ring
    · have h3 : ¬(i = j ∨ (i : ℕ) = j + 1) := fun h => h.elim hij (by omega)
      have h4 : ¬(j = i ∨ (j : ℕ) = i + 1) := fun h => h.elim hij.symm (by omega)
      rw [hc, if_neg (not_or.2 ⟨h1, h2⟩), if_pos rfl, if_pos rfl, if_neg h4, if_neg h3]
      simp

end SpecialLinear

section Bubbles

open scoped TensorProduct

/-- A closed diagram on the right of the empty diagram. -/
theorem drawRight_id {C : Type*} [Bicategory C] {a : C} (s : End (𝟙 a)) :
    drawRight (𝟙 a) s = s := by
  have h : End.asHom s ▷ 𝟙 a = (ρ_ (𝟙 a)).hom ≫ End.asHom s ≫ (ρ_ (𝟙 a)).inv := by simp
  have h' : (λ_ (𝟙 a)).inv ≫ (End.asHom s ▷ 𝟙 a) ≫ (λ_ (𝟙 a)).hom = End.asHom s := by
    rw [h, unitors_equal, unitors_inv_equal]
    simp
  exact h'

/-- The empty closed diagram on the right of a 1-morphism. -/
theorem drawRight_one {C : Type*} [Bicategory C] {a b : C} (f : a ⟶ b) :
    drawRight f (1 : End (𝟙 a)) = 1 := by
  have h : 𝟙 (𝟙 a) ▷ f = 𝟙 (𝟙 a ≫ f) := by simp
  exact (congrArg (λ_ f).conj h).trans (map_one (λ_ f).conj)

/-- Closed diagrams on the right of a 1-morphism are composed in the region of its source. -/
theorem drawRight_mul {C : Type*} [Bicategory C] {a b : C} (f : a ⟶ b) (s t : End (𝟙 a)) :
    drawRight f (s * t) = drawRight f s * drawRight f t := by
  have h : (End.asHom t ≫ End.asHom s) ▷ f = (End.asHom t ▷ f) ≫ (End.asHom s ▷ f) := by simp
  rw [drawRight, drawRight, drawRight, ← map_mul]
  exact congrArg (λ_ f).conj h

/-- A 2-morphism can be moved past a closed diagram on its right. -/
theorem comp_drawRight {C : Type*} [Bicategory C] {a b : C} {f g : a ⟶ b} (η : f ⟶ g)
    (s : End (𝟙 a)) : η ≫ drawRight g s = drawRight f s ≫ η := by
  have h : 𝟙 a ◁ η ≫ End.asHom s ▷ g = End.asHom s ▷ f ≫ 𝟙 a ◁ η := whisker_exchange _ _
  have h' : η ≫ (λ_ g).inv ≫ End.asHom s ▷ g ≫ (λ_ g).hom =
      ((λ_ f).inv ≫ End.asHom s ▷ f ≫ (λ_ f).hom) ≫ η := by
    rw [leftUnitor_inv_naturality_assoc, reassoc_of% h, leftUnitor_naturality]
    simp
  exact h'

/-- Diagrams placed on top of each other, each with a closed diagram on its right. -/
theorem comp_drawRight_comp {C : Type*} [Bicategory C] {a b : C} {f g e : a ⟶ b} (η : f ⟶ g)
    (θ : g ⟶ e) (s t : End (𝟙 a)) :
    (η ≫ drawRight g s) ≫ θ ≫ drawRight e t = (η ≫ θ) ≫ drawRight e (t * s) := by
  rw [drawRight_mul, End.mul_def, Category.assoc, ← reassoc_of% (comp_drawRight θ s),
    Category.assoc]

variable {I : Type u} {X : Type v} [AddCommGroup X] {k : Type w} [CommRing k] {α : I → X}
  {h : I → X →+ ℤ} {Q : I → I → MvPolynomial (Fin 2) k} {c : X → I → kˣ}
  [Fact (IsBubbleCompatible α h Q c)] (hdiag : ∀ s, Q s s = 0)
  (hsymm : ∀ s t, Q t s = MvPolynomial.rename (Equiv.swap 0 1) (Q s t)) {lam : X} {ν : Multiset I}
  {i j l : ObjectProperty.FullSubcategory fun f : B.obj k Q ⟶ B.obj k Q => (f.1 : Multiset I) = ν}

/-- The value of the map at a diagram and a polynomial in the bubbles. -/
theorem upward_tmul (d : i ⟶ j) (p : MvPolynomial (I × ℕ+) k) :
    upward hdiag hsymm i j (d ⊗ₜ p) =
      (upwardFunctor α h c lam (isRescaling_one Q) hdiag hsymm ν).map d ≫
        drawRight ((upwardFunctor α h c lam (isRescaling_one Q) hdiag hsymm ν).obj j)
          (evalBubbles k α h Q c lam p) :=
  TensorProduct.lift.tmul _ _

/-- Without bubbles, the map adds upward orientations to the diagram. -/
theorem upward_tmul_one (d : i ⟶ j) :
    upward hdiag hsymm i j (d ⊗ₜ 1) =
      (upwardFunctor α h c lam (isRescaling_one Q) hdiag hsymm ν).map d := by
  rw [upward_tmul, map_one, drawRight_one]
  exact Category.comp_id _

/-- Diagrams can be placed on top of each other, each with its own bubbles. -/
theorem upward_comp_tmul_mul (x : i ⟶ j) (y : j ⟶ l) (p q : MvPolynomial (I × ℕ+) k) :
    upward (α := α) (h := h) (c := c) (lam := lam) hdiag hsymm i l ((x ≫ y) ⊗ₜ (p * q)) =
      upward hdiag hsymm i j (x ⊗ₜ p) ≫ upward hdiag hsymm j l (y ⊗ₜ q) := by
  rw [upward_tmul, upward_tmul, upward_tmul, mul_comm, map_mul, CategoryTheory.Functor.map_comp]
  exact (comp_drawRight_comp (C := U k α h Q c) _ _ _ _).symm

end Bubbles

section RankOne

open scoped TensorProduct

/-- A character has the same value at a closed diagram and at the closed diagram on the right of a
supported 1-morphism. -/
theorem character_drawRight {Y : Type u} {L : Type v} {G : Type w} {k : Type w'} [CommRing k]
    {act : L → Y → Y} {reg : G → Y} {dom cod : G → List L}
    {R : Y → List L → List L → Set (PreCell k L G)} {S : Set Y} {val : G → k}
    (hR : ∀ b x y, ∀ ρ ∈ R b x y, ρ ∈ cells k act reg dom cod b x y → Supported act S b x →
      Supported act S b y → charHom act dom cod S val b ρ = 0)
    {a b : PresentedBicategory k act reg dom cod R} (f : a ⟶ b) (hf : Supported act S a.as f.1)
    (s : End (𝟙 a)) : character hR f f (drawRight f s) = character hR (𝟙 a) (𝟙 a) s := by
  obtain ⟨m, hm, rfl⟩ := exists_cell s
  rw [drawRight, Iso.conj_apply, character_comp, character_comp, cell_whiskerRight,
    leftUnitor_hom_eq_cell, leftUnitor_inv_eq_cell]
  have hf' : Supported act S a.as (𝟙 a ≫ f).1 := by simpa [comp_val] using hf
  have h1 : charHom act dom cod S val a.as (whisk k f.1 [] m) = charHom act dom cod S val a.as m :=
    charHom_whisk f.1 [] hm (by simpa using hf)
  have h0 : Supported act S a.as (𝟙 a : a ⟶ a).1 := hf.base_mem
  rw [character_cell hR hf hf', character_cell hR hf' hf', character_cell hR hf' hf,
    character_cell hR h0 h0, h1, map_one, one_mul, mul_one]

/-- In the two-dimensional representation of `sl₂` in which the dot is `ξ`, the image of the dot of
`R(ν)` has the value `a ξ`. -/
theorem characterU_upwardFunctor_dot {k : Type w} [CommRing k] (ξ : k) {a : Unit → kˣ}
    {b : Unit → Unit → kˣ} {P : Unit → Unit → MvPolynomial (Fin 2) k}
    (hab : IsRescaling a b P fun _ _ => 0) {ν : Multiset Unit}
    (hν : ((B.E k P ()).1 : Multiset Unit) = ν) :
    RankOne.characterU (fun _ _ => 0) 1 ξ _ _
        ((upwardFunctor RankOne.root RankOne.coroot (fun _ _ => 1) (-1) hab (fun _ => rfl)
          (fun _ _ => (map_zero _).symm) ν).map (ObjectProperty.homMk (B.dot k P ()) :
            (⟨B.E k P (), hν⟩ : ObjectProperty.FullSubcategory _) ⟶ ⟨B.E k P (), hν⟩)) =
      a () * ξ := by
  rw [upwardFunctor_eq]
  refine (character_cell (RankOne.charHom_U _ 1 ξ) RankOne.supported_E RankOne.supported_E
    _).trans (?_ : charHom _ _ _ _ _ _ (halfUp k RankOne.root (-1)
      (rescale (HalfGen.unit a b) (halfDot k [] () []))) = a () * ξ)
  simp [rescale_halfDot, U.obj, PresentedBicategory.as, PresentedBicategory.mk, gen, layerVal,
    Gen.dom, Gen.cod, Gen.dot, act, RankOne.root, RankOne.support, RankOne.val]

/-- In the two-dimensional representation of `sl₂` in which the dot is `ξ`, the dot on the strand
`E 1_{-1}`, placed to the left of a polynomial in the bubbles, has the value `ξ` times the value of
the polynomial at the powers of `ξ`. -/
theorem characterU_upward {k : Type w} [CommRing k] (ξ : k) (p : MvPolynomial (Unit × ℕ+) k)
    {ν : Multiset Unit} (hν : ((B.E k (fun _ _ => 0) ()).1 : Multiset Unit) = ν) :
    RankOne.characterU (fun _ _ => 0) 1 ξ _ _
        (upward (α := RankOne.root) (h := RankOne.coroot) (c := fun _ _ => 1) (lam := -1)
          (fun _ => rfl) (fun _ _ => (map_zero _).symm) ⟨B.E k (fun _ _ => 0) (), hν⟩
          ⟨B.E k (fun _ _ => 0) (), hν⟩
          (ObjectProperty.homMk (B.dot k (fun _ _ => 0) ()) ⊗ₜ p)) =
      ξ * MvPolynomial.eval (fun q => ξ ^ (q.2 : ℕ)) p := by
  rw [upward_tmul]
  refine (RankOne.characterU_comp _ 1 ξ _ _).trans (congrArg₂ (· * ·) ?_ ?_)
  · exact (characterU_upwardFunctor_dot ξ _ hν).trans (one_mul ξ)
  · refine (character_drawRight (RankOne.charHom_U _ 1 ξ) _ ?_ _).trans
      (characterU_evalBubbles k _ ξ (Or.inl rfl) p)
    rw [upwardFunctor_obj_val]
    exact RankOne.supported_E

end RankOne

end Published3.KacMoody
