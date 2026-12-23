import Canon.FiniteTypeFoundations.LMOFunctor.OpenDiagrams
import Canon.Jacobi.CompletedOpenAlgebra
import Canon.Lemmas.Algebra.Lie.TensorBracket
import Canon.Lemmas.Jacobi.ColouredOpenAlgebra
import Canon.Lemmas.Jacobi.TreeMapValues
import Canon.Lemmas.Links2.OpenJacobi.Numbered
import Canon.Published2.OpenJacobi.ColouredSeries

/-!
# Tests for the algebra of open Jacobi diagrams with coloured legs

For `p` colours the algebra is the algebra `B(p)` of the library, and its space is the library's
space of diagrams with numbered half-edges; for one colour the algebra of series is the completed
algebra of open diagrams. The product is the disjoint union, the colours tell struts apart, and
there are series with infinitely many terms.
-/

noncomputable section

namespace Published2.OpenJacobi.ColouredSeriesSanity

open Jacobi TangleDiagram SmallDiagram FiniteTypeFoundations ColouredSpace

variable {k : Type*} [CommRing k] {C : Type}

/-! ### The algebra -/

/-- The product of two diagrams is their disjoint union. -/
theorem of_mul_of (D E : TangleDiagram C) : of k D * of k E = of k (D.stack E) :=
  TangleSpace.stack_of_of k _ _ D E

/-- For the colours `0, …, p - 1` this is the algebra `B(p)`, and diagrams go to themselves. -/
theorem exists_algEquiv_colouredOpenAlgebra (p : ℕ) :
    ∃ e : colouredOpenAlgebra k p ≃ₐ[k] ColouredSpace k (Colour p),
      ∀ D, e (colouredOpenAlgebra.cls k p D) = of k D :=
  ⟨AlgEquiv.ofLinearEquiv (LinearEquiv.refl k _) rfl fun _ _ => rfl, fun _ => rfl⟩

open SharedLemmasB.JacobiReading in
/-- The diagrams with numbered half-edges span the same space: a diagram goes to each diagram with
numbered half-edges that has the same edges, cyclic orders and colours. -/
theorem exists_linearEquiv_colouredOpenJacobiSpace (p : ℕ) :
    ∃ e : ColouredSpace k (Fin p) ≃ₗ[k] ColouredOpenJacobiSpace k p,
      ∀ (T : TangleDiagram (Fin p)) (D : ColouredOpenJacobiDiagram p),
        Reads D.1 (T.embedSites (isPartialInv (colourSite p))).toSupport →
          e (of k T) = Submodule.Quotient.mk (.single D 1) :=
  ⟨numberedEquiv k p, fun _ _ => numberedEquiv_of⟩

/-- Two struts are equal exactly when their ends have the same colours. -/
theorem of_strandChord_eq_iff [Nontrivial k] {p : ℕ} (a b c d : Fin p) :
    of k (strandChord a b) = of k (strandChord c d) ↔ (a = c ∧ b = d) ∨ (a = d ∧ b = c) :=
  colouredOpenAlgebra.of_strandChord_eq_iff k a b c d

/-- A strut with two different colours is not a strut with twice the same colour. -/
theorem of_strandChord_ne :
    of ℚ (strandChord (0 : Fin 2) 0) ≠ of ℚ (strandChord (0 : Fin 2) 1) := by
  simp [of_strandChord_eq_iff]

/-- A tripod with two legs of the same colour vanishes when two is invertible. -/
theorem of_strandTripod_eq_zero [Invertible (2 : k)] {p : ℕ} (a c : Fin p) :
    of k (strandTripod a a c) = 0 :=
  colouredOpenAlgebra.of_strandTripod_eq_zero k a c

/-- A tripod whose legs have three different colours is not zero. -/
theorem of_strandTripod_ne_zero : of ℚ (strandTripod (0 : Fin 3) 1 2) ≠ 0 := by
  intro h
  have h0 : TangleSpace.of ℚ (fun _ : Fin 3 => SiteKind.asterisk) (strandTripod 0 1 2) = 0 := h
  have h1 := congrArg (FreeLieAlgebra.tensorCoord ℚ (Fin 3) 0 ∘ treeMap ℚ 3) h0
  simp only [Function.comp_apply, map_zero, treeMap_of_isTree ℚ 3 (strandTripod_isTree 0 1 2),
    strandTripod_treeTensor, map_add, FreeLieAlgebra.tensorCoord_single_tmul_self, add_zero,
    FreeLieAlgebra.tensorCoord_single_tmul_of_ne (show (1 : Fin 3) ≠ 0 by decide),
    FreeLieAlgebra.tensorCoord_single_tmul_of_ne (show (2 : Fin 3) ≠ 0 by decide)] at h1
  exact FreeLieAlgebra.lie_of_of_ne_zero (by decide) h1

/-- A bilinear identity holds when it holds for diagrams. -/
theorem hom_ext₂ {M : Type*} [AddCommGroup M] [Module k M]
    {f g : ColouredSpace k C →ₗ[k] ColouredSpace k C →ₗ[k] M}
    (h : ∀ D E, f (of k D) (of k E) = g (of k D) (of k E)) (a b : ColouredSpace k C) :
    f a b = g a b :=
  LinearMap.congr_fun₂ (TangleSpace.hom_ext (f := f) (g := g) fun D =>
    TangleSpace.hom_ext (f := f (of k D)) (g := g (of k D)) (h D)) a b

/-- Among the diagrams that may have components without legs the product is the disjoint union
too: reading a diagram there is multiplicative. -/
theorem ofOpenSpace_mul (a b : ColouredSpace ℚ C) :
    ofOpenSpace C (a * b) = ofOpenSpace C a * ofOpenSpace C b := by
  let φ : ColouredSpace ℚ C →ₗ[ℚ] DiagramSpace ℚ C := ofOpenSpace C
  refine hom_ext₂ (f := (LinearMap.mul ℚ _).compr₂ φ) (g := (LinearMap.mul ℚ _).compl₁₂ φ φ)
    (fun D E => ?_) a b
  change φ (of ℚ D * of ℚ E) = φ (of ℚ D) * φ (of ℚ E)
  rw [of_mul_of]
  refine (ofOpenSpace_of _).trans (Eq.trans ?_
    (congrArg₂ (· * ·) (ofOpenSpace_of D) (ofOpenSpace_of E)).symm)
  rw [DiagramSpace.of_mul_of]
  refine congrArg (DiagramSpace.of ℚ (D.graph.sum E.graph)) (funext fun l => ?_)
  rcases l with l | l
  · exact site_eq_of_mem _ (List.mem_append_left _ (List.mem_map_of_mem (D.mem_legs_site l)))
  · exact site_eq_of_mem _ (List.mem_append_right _ (List.mem_map_of_mem (E.mem_legs_site l)))

/-! ### Series -/

/-- For one colour the algebra is the algebra of open diagrams. -/
def oneColour [Invertible (2 : k)] : ColouredSpace k Unit ≃ₐ[k] OpenSpace k :=
  AlgEquiv.ofLinearEquiv (LinearEquiv.refl k (OpenSpace k)) rfl fun a b => by
    refine hom_ext₂ (f := LinearMap.mul k (ColouredSpace k Unit))
      (g := LinearMap.mul k (OpenSpace k)) (fun D E => ?_) a b
    refine (of_mul_of D E).trans (Eq.trans ?_ (OpenSpace.of_mul_of k D E).symm)
    exact TangleSpace.of_iso (Iso.of_same rfl (fun _ => rfl) ..)

theorem oneColour_mem [Invertible (2 : k)] (d : ℕ) (x) (h : x ∈ degreePart k Unit d) :
    oneColour x ∈ TangleSpace.degreePart k (fun _ : Unit => SiteKind.asterisk) d :=
  h

theorem oneColour_symm_mem [Invertible (2 : k)] (d : ℕ) (x)
    (h : x ∈ TangleSpace.degreePart k (fun _ : Unit => SiteKind.asterisk) d) :
    oneColour.symm x ∈ degreePart k Unit d :=
  h

/-- For one colour the algebra of series is the completed algebra of open diagrams. -/
theorem exists_algEquiv_completedOpenAlgebra [Invertible (2 : k)] :
    ∃ e : ColouredSeries k Unit ≃ₐ[k] completedOpenAlgebra k, ∀ x d,
      GradedCompletion.component _ d (e x) = oneColour (GradedCompletion.component _ d x) := by
  let f : ColouredSeries k Unit →ₐ[k] completedOpenAlgebra k :=
    GradedCompletion.map oneColour.toAlgHom oneColour_mem
  let g : completedOpenAlgebra k →ₐ[k] ColouredSeries k Unit :=
    GradedCompletion.map oneColour.symm.toAlgHom oneColour_symm_mem
  have hf : ∀ x d, GradedCompletion.component _ d (f x) =
      oneColour (GradedCompletion.component _ d x) := fun x d =>
    GradedCompletion.component_map _ _ d x
  have hg : ∀ x d, GradedCompletion.component _ d (g x) =
      oneColour.symm (GradedCompletion.component _ d x) :=
    fun x d => GradedCompletion.component_map _ _ d x
  exact ⟨AlgEquiv.ofAlgHom f g
    (AlgHom.ext fun x => GradedCompletion.ext fun d => (hf (g x) d).trans
      ((congrArg oneColour (hg x d)).trans (AlgEquiv.apply_symm_apply _ _)))
    (AlgHom.ext fun x => GradedCompletion.ext fun d => (hg (f x) d).trans
      ((congrArg oneColour.symm (hf x d)).trans (AlgEquiv.symm_apply_apply _ _))), hf⟩

/-- The geometric series of a strut has a term in every degree. -/
theorem exists_forall_component_ne_zero [Nontrivial k] [DecidableEq C] (c : C) :
    ∃ x : ColouredSeries k C, ∀ d, GradedCompletion.component _ d x = of k (strandChord c c) ^ d ∧
      of k (strandChord c c) ^ d ≠ 0 := by
  have h0 : (strandChord c c).degree = 1 := by
    change (Fintype.card Empty + Fintype.card (Fin 2)) / 2 = 1
    simp
  have h1 : of k (strandChord c c) ∈ degreePart k C 1 :=
    h0 ▸ TangleSpace.of_mem_degreePart k _ (strandChord c c)
  have h2 : ∀ d, of k (strandChord c c) ^ d ∈ degreePart k C d := fun d => by
    simpa using SetLike.pow_mem_graded d h1
  refine ⟨GradedCompletion.mk _ fun d => ⟨_, h2 d⟩, fun d => ⟨GradedCompletion.component_mk .., ?_⟩⟩
  have h3 : ∃ D : TangleDiagram C, Fintype.card D.V = 0 ∧ of k (strandChord c c) ^ d = of k D := by
    induction d with
    | zero => exact ⟨empty C, rfl, pow_zero _⟩
    | succ d ih =>
      obtain ⟨D, hD, h⟩ := ih
      refine ⟨D.stack (strandChord c c), ?_, by rw [pow_succ, h, of_mul_of]⟩
      exact (Fintype.card_sum ..).trans (by rw [hD]; rfl)
  obtain ⟨D, hD, h⟩ := h3
  exact h ▸ TangleSpace.of_ne_zero_of_card_eq_zero k _ D hD

/-- A strut is the term of degree one of a series. -/
theorem exists_component_one :
    ∃ x : ColouredSeries ℚ (Fin 1), GradedCompletion.component _ 1 x = of ℚ (strandChord 0 0) := by
  obtain ⟨x, hx⟩ := exists_forall_component_ne_zero (k := ℚ) (0 : Fin 1)
  exact ⟨x, (hx 1).1.trans (pow_one _)⟩

end Published2.OpenJacobi.ColouredSeriesSanity

end
