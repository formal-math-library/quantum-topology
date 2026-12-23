import Canon.Topology.Knot.FiniteType.ChordDiagram.Long

noncomputable section

namespace LinearChordDiagram

variable (R : Type*) [CommRing R]

/-- The linear 4T relators `D₂ - D₁ + D₄ - D₃` among all linear chord diagrams, of every order.
See more: cdm-vassiliev-book, §4.7, unnumbered. -/
def printedFourTermRelators : Submodule R (LinearChordDiagram →₀ R) :=
  Submodule.span R {x | ∃ D₁ D₂ D₃ D₄, IsFourTerm D₁ D₂ D₃ D₄ ∧
    x = .single D₂ 1 - .single D₁ 1 + .single D₄ 1 - .single D₃ 1}

/-- `(A^fr)_long` in the printed one-quotient form: linear chord diagrams of all degrees modulo the
relators of `IsFourTerm`. That these relators are the book's pictured 4-term relations is not shown
here. The book defines this space as the span of linear chord diagrams modulo the 4-term
relations.
See more: cdm-vassiliev-book, §4.7, unnumbered. -/
abbrev PrintedGradedModule : Type _ := (LinearChordDiagram →₀ R) ⧸ printedFourTermRelators R

/-- A linear 4T relator lies in the span of the linear 4T relators. -/
theorem relator_mem_printedFourTermRelators {D₁ D₂ D₃ D₄ : LinearChordDiagram}
    (h : IsFourTerm D₁ D₂ D₃ D₄) :
    (.single D₂ 1 - .single D₁ 1 + .single D₄ 1 - .single D₃ 1 : LinearChordDiagram →₀ R) ∈
      printedFourTermRelators R :=
  Submodule.subset_span ⟨D₁, D₂, D₃, D₄, h, rfl⟩

/-- The additive group of `(A^fr)_long`, summand by summand. (The summands carry the quotient's
own additive monoid, which instance search does not match with that of the quotient's group.) -/
local instance : AddCommGroup (GradedFramedModule R) :=
  @DirectSum.instAddCommGroup ℕ (FramedModule R) fun _ => inferInstance

/-- The class of a linear chord diagram in the summand of its own order. -/
def ofDiagram (D : LinearChordDiagram) : GradedFramedModule R :=
  DirectSum.lof R ℕ (FramedModule R) D.degree (Submodule.Quotient.mk (.single ⟨D, rfl⟩ 1))

/-- The class of a diagram may be read in any summand whose index is provably its order. -/
theorem ofDiagram_eq {n : ℕ} (D : LinearChordDiagram) (h : D.degree = n) :
    ofDiagram R D =
      DirectSum.lof R ℕ (FramedModule R) n (Submodule.Quotient.mk (.single ⟨D, h⟩ 1)) := by
  subst h
  rfl

/-- The map from the order-`n` summand to the printed space, a diagram to its class. -/
def toPrinted (n : ℕ) : FramedModule R n →ₗ[R] PrintedGradedModule R :=
  (fourTermRelators R n).liftQ
    ((printedFourTermRelators R).mkQ ∘ₗ Finsupp.lmapDomain R R Subtype.val) <|
    Submodule.span_le.2 fun _ ⟨D, h, h4, hx⟩ => by
      subst hx
      rw [SetLike.mem_coe, LinearMap.mem_ker, LinearMap.comp_apply, Submodule.mkQ_apply,
        Submodule.Quotient.mk_eq_zero]
      simp only [map_sub, map_add, Finsupp.lmapDomain_apply, Finsupp.mapDomain_single]
      exact relator_mem_printedFourTermRelators R h4

/-- On generators, `toPrinted` sends the class of a diagram to the class of the same diagram. -/
theorem toPrinted_mk {n : ℕ} (D : {D : LinearChordDiagram // D.degree = n}) (r : R) :
    toPrinted R n (Submodule.Quotient.mk (.single D r)) =
      Submodule.Quotient.mk (.single D.1 r) := by
  change Submodule.Quotient.mk (Finsupp.mapDomain Subtype.val (Finsupp.single D r)) = _
  rw [Finsupp.mapDomain_single]

/-- The map from the printed space to the direct sum, a diagram to its class in its own order. -/
def fromPrinted : PrintedGradedModule R →ₗ[R] GradedFramedModule R :=
  (printedFourTermRelators R).liftQ (Finsupp.linearCombination R (ofDiagram R)) <|
    Submodule.span_le.2 fun _ ⟨D₁, D₂, D₃, D₄, h4, hx⟩ => by
      subst hx
      obtain ⟨h2, h3, h4', -⟩ := id h4
      have hx : (Finsupp.single ⟨D₂, h2⟩ 1 - Finsupp.single ⟨D₁, rfl⟩ 1 +
          Finsupp.single ⟨D₄, h4'⟩ 1 - Finsupp.single ⟨D₃, h3⟩ 1 :
            {D : LinearChordDiagram // D.degree = D₁.degree} →₀ R) ∈
          fourTermRelators R D₁.degree :=
        Submodule.subset_span ⟨![D₁, D₂, D₃, D₄], fun i => by
          fin_cases i <;> simp [h2, h3, h4'], h4, rfl⟩
      have key : (DirectSum.lof R ℕ (FramedModule R) D₁.degree ∘ₗ (fourTermRelators R _).mkQ)
          (Finsupp.single ⟨D₂, h2⟩ 1 - Finsupp.single ⟨D₁, rfl⟩ 1 +
            Finsupp.single ⟨D₄, h4'⟩ 1 - Finsupp.single ⟨D₃, h3⟩ 1) = 0 := by
        rw [LinearMap.comp_apply, Submodule.mkQ_apply, (Submodule.Quotient.mk_eq_zero _).2 hx,
          map_zero]
      simp only [SetLike.mem_coe, LinearMap.mem_ker, map_sub, map_add,
        Finsupp.linearCombination_single, one_smul]
      rw [ofDiagram_eq R D₁ rfl, ofDiagram_eq R D₂ h2, ofDiagram_eq R D₃ h3,
        ofDiagram_eq R D₄ h4']
      simpa only [map_sub, map_add, LinearMap.comp_apply, Submodule.mkQ_apply,
        Submodule.Quotient.mk_sub, Submodule.Quotient.mk_add] using key

/-- On generators, `fromPrinted` sends the class of a diagram to its class in its own order. -/
theorem fromPrinted_mk (D : LinearChordDiagram) :
    fromPrinted R (Submodule.Quotient.mk (.single D 1)) = ofDiagram R D := by
  change Finsupp.linearCombination R (ofDiagram R) (Finsupp.single D 1) = _
  rw [Finsupp.linearCombination_single]
  exact one_smul R _

/-- `(A^fr)_long = ⨁ₙ (A^fr_n)_long` agrees with the printed space: the linear chord diagrams of
all orders modulo the span of all linear 4T relators `D₂ - D₁ + D₄ - D₃`. -/
def gradedEquivPrinted : GradedFramedModule R ≃ₗ[R] PrintedGradedModule R :=
  LinearEquiv.ofLinearMap (DirectSum.toModule R ℕ _ (toPrinted R)) (fromPrinted R)
    (Submodule.linearMap_qext _ (Finsupp.lhom_ext' fun D => LinearMap.ext_ring (by
      change DirectSum.toModule R ℕ _ (toPrinted R)
        (fromPrinted R (Submodule.Quotient.mk (.single D 1))) = Submodule.Quotient.mk (.single D 1)
      rw [fromPrinted_mk, ofDiagram, DirectSum.toModule_lof, toPrinted_mk])))
    (DirectSum.linearMap_ext R fun n => Submodule.linearMap_qext _
      (Finsupp.lhom_ext' fun D => LinearMap.ext_ring (by
        change fromPrinted R (DirectSum.toModule R ℕ _ (toPrinted R)
            (DirectSum.lof R ℕ (FramedModule R) n (Submodule.Quotient.mk (.single D 1)))) =
          DirectSum.lof R ℕ (FramedModule R) n (Submodule.Quotient.mk (.single D 1))
        rw [DirectSum.toModule_lof, toPrinted_mk, fromPrinted_mk, ofDiagram_eq R D.1 D.2])))

/-- The two readings of `(A^fr)_long` are linearly equivalent. -/
theorem nonempty_gradedEquivPrinted :
    Nonempty (GradedFramedModule R ≃ₗ[R] PrintedGradedModule R) :=
  ⟨gradedEquivPrinted R⟩

/-- The equivalence sends the class of a diagram of order `n` to the class of the same diagram. -/
theorem gradedEquivPrinted_lof {n : ℕ} (D : {D : LinearChordDiagram // D.degree = n}) (r : R) :
    gradedEquivPrinted R
        (DirectSum.lof R ℕ (FramedModule R) n (Submodule.Quotient.mk (.single D r))) =
      Submodule.Quotient.mk (.single D.1 r) := by
  change DirectSum.toModule R ℕ _ (toPrinted R)
    (DirectSum.lof R ℕ (FramedModule R) n (Submodule.Quotient.mk (.single D r))) = _
  rw [DirectSum.toModule_lof, toPrinted_mk]

/-- The inverse sends the class of a diagram to its class in the summand of its own order. -/
theorem gradedEquivPrinted_symm_mk (D : LinearChordDiagram) (r : R) :
    (gradedEquivPrinted R).symm (Submodule.Quotient.mk (.single D r)) =
      DirectSum.lof R ℕ (FramedModule R) D.degree
        (Submodule.Quotient.mk (.single ⟨D, rfl⟩ r)) := by
  rw [LinearEquiv.symm_apply_eq, gradedEquivPrinted_lof]

/-- The partner of an endpoint of `D` is an endpoint of `D`. -/
theorem pair_lt_of_lt {D : LinearChordDiagram} {i : ℕ} (h : i < 2 * D.degree) :
    D.pair i < 2 * D.degree := by
  by_contra h'
  have h1 := (D.pair_eq_self (D.pair i)).2 (by omega)
  rw [D.pair_pair] at h1
  exact absurd ((D.pair_eq_self i).1 h1.symm) (by omega)

/-- Concatenation of linear chord diagrams is associative. -/
theorem concat_concat_eq (D E F : LinearChordDiagram) :
    (D.concat E).concat F = D.concat (E.concat F) := by
  rw [LinearChordDiagram.ext_iff]
  refine ⟨by simp [concat, Nat.add_assoc], funext fun i => ?_⟩
  simp only [concat, Nat.sub_sub, mul_add]
  split_ifs <;> omega

/-- The empty diagram is a left unit for concatenation. -/
theorem empty_concat_eq (E : LinearChordDiagram) : empty.concat E = E := by
  rw [LinearChordDiagram.ext_iff]
  refine ⟨by simp [concat, empty], funext fun i => ?_⟩
  simp [concat, empty]

/-- The empty diagram is a right unit for concatenation. -/
theorem concat_empty_eq (D : LinearChordDiagram) : D.concat empty = D := by
  rw [LinearChordDiagram.ext_iff]
  refine ⟨by simp [concat, empty], funext fun i => ?_⟩
  simp only [concat, empty, id_eq]
  split_ifs with h
  · rfl
  · have := (D.pair_eq_self i).2 (by omega)
    omega

/-- A relabelling `D' = g ∘ D ∘ f` of the endpoints of `D` that fixes the points beyond `D`
survives concatenation with `E` on the right. -/
theorem pair_concat_conj_right {D D' : LinearChordDiagram} (E : LinearChordDiagram)
    (hd : D'.degree = D.degree) (f g : ℕ → ℕ)
    (hf : ∀ j, j < 2 * D.degree → f j < 2 * D.degree) (hf' : ∀ j, 2 * D.degree ≤ j → f j = j)
    (hg' : ∀ j, 2 * D.degree ≤ j → g j = j) (H : ∀ i, D'.pair i = g (D.pair (f i))) (i : ℕ) :
    (D'.concat E).pair i = g ((D.concat E).pair (f i)) := by
  change (if i < 2 * D'.degree then D'.pair i else E.pair (i - 2 * D'.degree) + 2 * D'.degree) =
    g (if f i < 2 * D.degree then D.pair (f i) else E.pair (f i - 2 * D.degree) + 2 * D.degree)
  rw [hd]
  by_cases hi : i < 2 * D.degree
  · rw [if_pos hi, if_pos (hf i hi), H]
  · rw [if_neg hi, hf' i (by omega), if_neg hi]
    exact (hg' _ (Nat.le_add_left _ _)).symm

/-- A relabelling `E' = g ∘ E ∘ f` of the endpoints of `E` survives concatenation with `D` on
the left, shifted by the `2 deg D` endpoints of `D`. -/
theorem pair_concat_conj_left {E E' : LinearChordDiagram} (D : LinearChordDiagram)
    (f g f' g' : ℕ → ℕ)
    (hf : ∀ j, j < 2 * D.degree → f' j = j) (hg : ∀ j, j < 2 * D.degree → g' j = j)
    (hf2 : ∀ j, 2 * D.degree ≤ j → f' j = f (j - 2 * D.degree) + 2 * D.degree)
    (hg2 : ∀ j, g' (j + 2 * D.degree) = g j + 2 * D.degree)
    (H : ∀ i, E'.pair i = g (E.pair (f i))) (i : ℕ) :
    (D.concat E').pair i = g' ((D.concat E).pair (f' i)) := by
  change (if i < 2 * D.degree then D.pair i else E'.pair (i - 2 * D.degree) + 2 * D.degree) =
    g' (if f' i < 2 * D.degree then D.pair (f' i) else
      E.pair (f' i - 2 * D.degree) + 2 * D.degree)
  by_cases hi : i < 2 * D.degree
  · rw [if_pos hi, hf i hi, if_pos hi, hg _ (pair_lt_of_lt hi)]
  · rw [if_neg hi, hf2 i (by omega),
      if_neg (show ¬ (f (i - 2 * D.degree) + 2 * D.degree < 2 * D.degree) by omega),
      Nat.add_sub_cancel, hg2, H]

/-- A 4T quadruple stays one after concatenating the same diagram on the right. -/
theorem IsFourTerm.concat_right {D₁ D₂ D₃ D₄ : LinearChordDiagram} (h : IsFourTerm D₁ D₂ D₃ D₄)
    (E : LinearChordDiagram) :
    IsFourTerm (D₁.concat E) (D₂.concat E) (D₃.concat E) (D₄.concat E) := by
  obtain ⟨h2, h3, h4, a, b, ha, hab, hpa, H2, H3, H4⟩ := h
  have ha2 : a < 2 * D₁.degree := by
    by_contra h'
    have := (D₁.pair_eq_self a).2 (by omega)
    omega
  have hb2 : b < 2 * D₁.degree := by
    rw [← hpa]
    exact pair_lt_of_lt ha2
  refine ⟨by simp [concat, h2], by simp [concat, h3], by simp [concat, h4], a, b, ha, hab,
    ?_, ?_, ?_, ?_⟩
  · change (if a < 2 * D₁.degree then D₁.pair a else _) = b
    rw [if_pos ha2, hpa]
  · exact pair_concat_conj_right E h2 (Equiv.swap (a - 1) a) (Equiv.swap (a - 1) a)
      (fun j hj => by rw [Equiv.swap_apply_def]; split_ifs <;> omega)
      (fun j hj => Equiv.swap_apply_of_ne_of_ne (by omega) (by omega))
      (fun j hj => Equiv.swap_apply_of_ne_of_ne (by omega) (by omega)) H2
  · exact pair_concat_conj_right E h3
      (fun i => if i = b - 1 then a - 1 else if a - 1 ≤ i ∧ i < b - 1 then i + 1 else i)
      (fun j => if j = a - 1 then b - 1 else if a ≤ j ∧ j < b then j - 1 else j)
      (fun j hj => by split_ifs <;> omega)
      (fun j hj => by split_ifs <;> omega)
      (fun j hj => by split_ifs <;> omega) H3
  · have h43 : D₄.degree = D₃.degree := h4.trans h3.symm
    exact pair_concat_conj_right E h43 (Equiv.swap (b - 1) b) (Equiv.swap (b - 1) b)
      (fun j hj => by rw [h3] at hj ⊢; rw [Equiv.swap_apply_def]; split_ifs <;> omega)
      (fun j hj => by
        rw [h3] at hj
        exact Equiv.swap_apply_of_ne_of_ne (by omega) (by omega))
      (fun j hj => by
        rw [h3] at hj
        exact Equiv.swap_apply_of_ne_of_ne (by omega) (by omega)) H4

/-- A 4T quadruple stays one after concatenating the same diagram on the left. -/
theorem IsFourTerm.concat_left {E₁ E₂ E₃ E₄ : LinearChordDiagram} (h : IsFourTerm E₁ E₂ E₃ E₄)
    (D : LinearChordDiagram) :
    IsFourTerm (D.concat E₁) (D.concat E₂) (D.concat E₃) (D.concat E₄) := by
  obtain ⟨h2, h3, h4, a, b, ha, hab, hpa, H2, H3, H4⟩ := h
  refine ⟨by simp [concat, h2], by simp [concat, h3], by simp [concat, h4], a + 2 * D.degree,
    b + 2 * D.degree, by omega, by omega, ?_, ?_, ?_, ?_⟩
  · change (if a + 2 * D.degree < 2 * D.degree then D.pair (a + 2 * D.degree) else
      E₁.pair (a + 2 * D.degree - 2 * D.degree) + 2 * D.degree) = _
    rw [if_neg (show ¬ (a + 2 * D.degree < 2 * D.degree) by omega), Nat.add_sub_cancel, hpa]
  · exact pair_concat_conj_left D (Equiv.swap (a - 1) a) (Equiv.swap (a - 1) a)
      (Equiv.swap (a + 2 * D.degree - 1) (a + 2 * D.degree))
      (Equiv.swap (a + 2 * D.degree - 1) (a + 2 * D.degree))
      (fun j hj => Equiv.swap_apply_of_ne_of_ne (by omega) (by omega))
      (fun j hj => Equiv.swap_apply_of_ne_of_ne (by omega) (by omega))
      (fun j hj => by simp only [Equiv.swap_apply_def]; split_ifs <;> omega)
      (fun j => by simp only [Equiv.swap_apply_def]; split_ifs <;> omega) H2
  · exact pair_concat_conj_left D
      (fun i => if i = b - 1 then a - 1 else if a - 1 ≤ i ∧ i < b - 1 then i + 1 else i)
      (fun j => if j = a - 1 then b - 1 else if a ≤ j ∧ j < b then j - 1 else j)
      (fun i => if i = b + 2 * D.degree - 1 then a + 2 * D.degree - 1 else
        if a + 2 * D.degree - 1 ≤ i ∧ i < b + 2 * D.degree - 1 then i + 1 else i)
      (fun j => if j = a + 2 * D.degree - 1 then b + 2 * D.degree - 1 else
        if a + 2 * D.degree ≤ j ∧ j < b + 2 * D.degree then j - 1 else j)
      (fun j hj => by split_ifs <;> omega)
      (fun j hj => by split_ifs <;> omega)
      (fun j hj => by split_ifs <;> omega)
      (fun j => by split_ifs <;> omega) H3
  · exact pair_concat_conj_left D (Equiv.swap (b - 1) b) (Equiv.swap (b - 1) b)
      (Equiv.swap (b + 2 * D.degree - 1) (b + 2 * D.degree))
      (Equiv.swap (b + 2 * D.degree - 1) (b + 2 * D.degree))
      (fun j hj => Equiv.swap_apply_of_ne_of_ne (by omega) (by omega))
      (fun j hj => Equiv.swap_apply_of_ne_of_ne (by omega) (by omega))
      (fun j hj => by simp only [Equiv.swap_apply_def]; split_ifs <;> omega)
      (fun j => by simp only [Equiv.swap_apply_def]; split_ifs <;> omega) H4

/-- Two linear maps out of the printed space agree once they agree on the diagrams. -/
theorem printed_ext {M : Type*} [AddCommGroup M] [Module R M]
    {φ ψ : PrintedGradedModule R →ₗ[R] M}
    (h : ∀ E, φ (Submodule.Quotient.mk (.single E 1)) = ψ (Submodule.Quotient.mk (.single E 1))) :
    φ = ψ := by
  ext E
  exact h E

/-- Concatenation on the left with `D`, on the printed space. -/
def leftConcat (D : LinearChordDiagram) : PrintedGradedModule R →ₗ[R] PrintedGradedModule R :=
  (printedFourTermRelators R).mapQ (printedFourTermRelators R)
    (Finsupp.lmapDomain R R D.concat) <|
    Submodule.span_le.2 fun _ ⟨E₁, E₂, E₃, E₄, h, hx⟩ => by
      subst hx
      rw [SetLike.mem_coe, Submodule.mem_comap]
      simp only [map_sub, map_add, Finsupp.lmapDomain_apply, Finsupp.mapDomain_single]
      exact relator_mem_printedFourTermRelators R (h.concat_left D)

/-- `leftConcat D` sends the class of `E` to the class of `D E`. -/
theorem leftConcat_mk (D E : LinearChordDiagram) :
    leftConcat R D (Submodule.Quotient.mk (.single E 1)) =
      Submodule.Quotient.mk (.single (D.concat E) 1) := by
  change Submodule.Quotient.mk (Finsupp.mapDomain D.concat (Finsupp.single E 1)) = _
  rw [Finsupp.mapDomain_single]

/-- The action of `A(↑)` on the printed space by concatenation on the left. -/
def toEndPrinted : LinearChordDiagramAlgebra R →ₐ[R] Module.End R (PrintedGradedModule R) :=
  RingQuot.liftAlgHom R ⟨LinearChordDiagram.liftMul R (leftConcat R)
    (show leftConcat R LinearChordDiagram.empty = 1 from printed_ext R fun F => by
      rw [leftConcat_mk, empty_concat_eq, Module.End.one_apply])
    (show ∀ D E, leftConcat R (D.concat E) = leftConcat R D * leftConcat R E from
      fun D E => printed_ext R fun F => by
        rw [Module.End.mul_apply, leftConcat_mk, leftConcat_mk, leftConcat_mk, concat_concat_eq]),
    fun _ _ h => by
      refine h.map_eq _ fun D₁ D₂ D₃ D₄ h => ?_
      simp only [LinearChordDiagram.liftMul_of]
      refine printed_ext R fun F => ?_
      rw [LinearMap.add_apply, LinearMap.add_apply, leftConcat_mk, leftConcat_mk, leftConcat_mk,
        leftConcat_mk, ← sub_eq_zero]
      have e := (Submodule.Quotient.mk_eq_zero _).2
        (relator_mem_printedFourTermRelators R (h.concat_right F))
      rw [Submodule.Quotient.mk_sub, Submodule.Quotient.mk_add, Submodule.Quotient.mk_sub] at e
      rw [← e]
      abel⟩

/-- From `A(↑)` to the printed space: act on the class of the empty diagram. -/
def algebraToPrinted : LinearChordDiagramAlgebra R →ₗ[R] PrintedGradedModule R :=
  LinearMap.applyₗ (Submodule.Quotient.mk (.single empty 1) : PrintedGradedModule R) ∘ₗ
    (toEndPrinted R).toLinearMap

/-- `algebraToPrinted` sends the class of a diagram in `A(↑)` to its class. -/
theorem algebraToPrinted_mk (D : LinearChordDiagram) :
    algebraToPrinted R (LinearChordDiagramAlgebra.mk R D) =
      Submodule.Quotient.mk (.single D 1) := by
  change toEndPrinted R (RingQuot.mkAlgHom R _ (MonoidAlgebra.of R LinearChordDiagram D))
    (Submodule.Quotient.mk (.single empty 1)) = _
  rw [toEndPrinted, RingQuot.liftAlgHom_mkAlgHom_apply, LinearChordDiagram.liftMul_of,
      leftConcat_mk,
    concat_empty_eq]

/-- From the printed space to `A(↑)`: a diagram to its class. -/
def printedToAlgebra : PrintedGradedModule R →ₗ[R] LinearChordDiagramAlgebra R :=
  (printedFourTermRelators R).liftQ
    (Finsupp.linearCombination R (LinearChordDiagramAlgebra.mk R)) <|
    Submodule.span_le.2 fun _ ⟨D₁, D₂, D₃, D₄, h, hx⟩ => by
      subst hx
      rw [SetLike.mem_coe, LinearMap.mem_ker]
      simp only [map_sub, map_add, Finsupp.linearCombination_single, one_smul]
      have e := RingQuot.mkAlgHom_rel R
        (LinearChordDiagram.Rel.fourTerm (R := R) h)
      rw [map_add, map_add] at e
      change LinearChordDiagramAlgebra.mk R D₂ + LinearChordDiagramAlgebra.mk R D₄ =
        LinearChordDiagramAlgebra.mk R D₁ + LinearChordDiagramAlgebra.mk R D₃ at e
      rw [show ∀ x y z w : LinearChordDiagramAlgebra R, x - y + z - w = (x + z) - (y + w) from
        fun _ _ _ _ => by abel, e, sub_self]

/-- `printedToAlgebra` sends the class of a diagram to its class in `A(↑)`. -/
theorem printedToAlgebra_mk (D : LinearChordDiagram) :
    printedToAlgebra R (Submodule.Quotient.mk (.single D 1)) =
      LinearChordDiagramAlgebra.mk R D := by
  change Finsupp.linearCombination R (LinearChordDiagramAlgebra.mk R) (Finsupp.single D 1) = _
  rw [Finsupp.linearCombination_single, one_smul]

/-- Every element of `A(↑)` is a linear combination of classes of diagrams. -/
theorem printedToAlgebra_surjective : Function.Surjective (printedToAlgebra R) := by
  have hS : ∀ x : LinearChordDiagramAlgebra R,
      x ∈ Submodule.span R (Set.range (LinearChordDiagramAlgebra.mk R)) := by
    intro x
    obtain ⟨y, rfl⟩ := RingQuot.mkAlgHom_surjective R (LinearChordDiagram.Rel R) x
    induction y using MonoidAlgebra.induction_on with
    | of D => exact Submodule.subset_span ⟨D, rfl⟩
    | smul r a ha => rw [map_smul]; exact Submodule.smul_mem _ r ha
    | add a b ha hb =>
      rw [map_add]
      exact add_mem ha hb
  have hle : Submodule.span R (Set.range (LinearChordDiagramAlgebra.mk R)) ≤
      LinearMap.range (printedToAlgebra R) :=
    Submodule.span_le.2 (by
      rintro _ ⟨D, rfl⟩
      exact ⟨_, printedToAlgebra_mk R D⟩)
  exact fun x => LinearMap.mem_range.1 (hle (hS x))

/-- `algebraToPrinted` undoes `printedToAlgebra`. -/
theorem algebraToPrinted_comp_printedToAlgebra :
    algebraToPrinted R ∘ₗ printedToAlgebra R = LinearMap.id :=
  printed_ext R fun D => by
    change algebraToPrinted R (printedToAlgebra R (Submodule.Quotient.mk (.single D 1))) = _
    rw [printedToAlgebra_mk, algebraToPrinted_mk]
    rfl

/-- The printed space is linearly equivalent to the algebra `A(↑)`, a diagram to its class. -/
def printedEquivAlgebra : PrintedGradedModule R ≃ₗ[R] LinearChordDiagramAlgebra R :=
  LinearEquiv.ofLinearMap (printedToAlgebra R) (algebraToPrinted R)
    (LinearMap.ext fun x => by
      obtain ⟨p, rfl⟩ := printedToAlgebra_surjective R x
      exact congrArg (printedToAlgebra R)
        (LinearMap.congr_fun (algebraToPrinted_comp_printedToAlgebra R) p))
    (algebraToPrinted_comp_printedToAlgebra R)

/-- `(A^fr)_long = ⨁ₙ (A^fr_n)_long` is linearly equivalent to the algebra `A(↑)` of linear
chord diagrams modulo 4T with the concatenation product. -/
def gradedEquivAlgebra : GradedFramedModule R ≃ₗ[R] LinearChordDiagramAlgebra R :=
  (gradedEquivPrinted R).trans (printedEquivAlgebra R)

/-- `(A^fr)_long` and `A(↑)` are linearly equivalent. -/
theorem nonempty_gradedEquivAlgebra :
    Nonempty (GradedFramedModule R ≃ₗ[R] LinearChordDiagramAlgebra R) :=
  ⟨gradedEquivAlgebra R⟩

/-- Degree by degree: the class of a diagram of order `n` in the summand `n` goes to its class in
`A(↑)`. -/
theorem gradedEquivAlgebra_lof {n : ℕ} (D : {D : LinearChordDiagram // D.degree = n}) :
    gradedEquivAlgebra R
        (DirectSum.lof R ℕ (FramedModule R) n (Submodule.Quotient.mk (.single D 1))) =
      LinearChordDiagramAlgebra.mk R D.1 := by
  rw [gradedEquivAlgebra, LinearEquiv.trans_apply, gradedEquivPrinted_lof]
  exact printedToAlgebra_mk R D.1

/-- The summand `n` of `(A^fr)_long` goes into `A(↑)` injectively. -/
theorem gradedEquivAlgebra_lof_injective (n : ℕ) :
    Function.Injective
      ((gradedEquivAlgebra R).toLinearMap ∘ₗ DirectSum.lof R ℕ (FramedModule R) n) :=
  fun x y hxy => DirectSum.of_injective (β := FramedModule R) n (by
    rw [← DirectSum.lof_eq_of R, ← DirectSum.lof_eq_of R]
    exact (gradedEquivAlgebra R).injective hxy)

/-- The summand `n` of `(A^fr)_long` goes onto the span in `A(↑)` of the classes of the diagrams
of order `n`. -/
theorem range_gradedEquivAlgebra_lof (n : ℕ) :
    LinearMap.range ((gradedEquivAlgebra R).toLinearMap ∘ₗ DirectSum.lof R ℕ (FramedModule R) n) =
      Submodule.span R (LinearChordDiagramAlgebra.mk R '' {D | D.degree = n}) := by
  apply le_antisymm
  · rintro _ ⟨x, rfl⟩
    obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective _ x
    induction y using Finsupp.induction_linear with
    | zero =>
      rw [Submodule.Quotient.mk_zero, map_zero]
      exact zero_mem _
    | add f g hf hg =>
      rw [Submodule.Quotient.mk_add, map_add]
      exact add_mem hf hg
    | single D r =>
      rw [← Finsupp.smul_single_one, Submodule.Quotient.mk_smul, map_smul]
      refine Submodule.smul_mem _ r (Submodule.subset_span ⟨D.1, D.2, ?_⟩)
      exact (gradedEquivAlgebra_lof R D).symm
  · rw [Submodule.span_le]
    rintro _ ⟨D, hD, rfl⟩
    exact ⟨Submodule.Quotient.mk (.single ⟨D, hD⟩ 1), gradedEquivAlgebra_lof R ⟨D, hD⟩⟩

/-- Degree by degree: `(A^fr_n)_long` is linearly equivalent to the span in `A(↑)` of the classes
of the diagrams of order `n`, a diagram to its class. -/
def framedModuleEquivSpan (n : ℕ) :
    FramedModule R n ≃ₗ[R]
      Submodule.span R (LinearChordDiagramAlgebra.mk R '' {D | D.degree = n}) :=
  (LinearEquiv.ofInjective _ (gradedEquivAlgebra_lof_injective R n)).trans
    (LinearEquiv.ofEq _ _ (range_gradedEquivAlgebra_lof R n))

/-- `framedModuleEquivSpan` sends the class of a diagram to its class in `A(↑)`. -/
theorem framedModuleEquivSpan_mk {n : ℕ} (D : {D : LinearChordDiagram // D.degree = n}) :
    (framedModuleEquivSpan R n (Submodule.Quotient.mk (.single D 1)) :
      LinearChordDiagramAlgebra R) = LinearChordDiagramAlgebra.mk R D.1 :=
  gradedEquivAlgebra_lof R D

end LinearChordDiagram

end
