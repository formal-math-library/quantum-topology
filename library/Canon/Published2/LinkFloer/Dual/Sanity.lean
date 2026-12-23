/-
Tests for the dual of a Heegaard diagram of a link.
-/
import Canon.FloerAnalysis.Moves
import Canon.Lemmas.FloerAnalysis.HAT.DiagramCurves
import Canon.Lemmas.HeegaardFloer.Reversal.Diagram
import Canon.Lemmas.Knot.Isotopy
import Canon.Manifold3.LinkDiagram
import Canon.Published2.LinkFloer.Dual
import Canon.Published2.LinkFloer.Grading

/-!
# Tests for the dual of a Heegaard diagram of a link

* The manifold: if a diagram is placed in an oriented three-manifold as a diagram of a link, then
  its dual, placed by the same map, is a diagram of the reversed link in the manifold with the
  opposite orientation.
* The dual of the dual is the given diagram, and no diagram is its own dual.
* A diagram and its dual have the same generators and the same components of the link; the relative
  gradings of the dual are the negatives of those of the diagram.
-/

namespace Published2.LinkFloer.DualSanity

open Set FloerAnalysis HeegaardFloer
open scoped Manifold ContDiff

variable (D : LinkDiagram)

/-- The dual of the dual is the diagram itself. -/
theorem dual_dual : D.dual.dual = D :=
  rfl

/-- No diagram is its own dual: a lower circle is never an upper circle. -/
theorem dual_ne : D.dual ≠ D := by
  intro h
  have h₀ : dualDiagram D.toPointedDiagram = D.toPointedDiagram :=
    congrArg LinkDiagram.toPointedDiagram h
  have h₁ : D.upper = D.lower := eq_of_heq (congr_arg_heq PointedDiagram.lower h₀)
  have h₂ := D.transverse ⟨0, D.d_pos⟩ ⟨0, D.d_pos⟩ 1 1 (by rw [h₁])
  rw [h₁, Complex.mul_im, Complex.conj_re, Complex.conj_im] at h₂
  exact h₂ (by ring)

/-! ### The link of the dual -/

section Manifold

variable {M : Type*} [TopologicalSpace M] [T2Space M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]

/-- A Heegaard diagram compatible with a link is one compatible with the reversed link, when the two
handlebodies and the two families of circles are exchanged. -/
theorem isLinkDiagram_exchange {g k l : ℕ} {H₁ H₂ : Set M} {α β : Fin (g + k - 1) → Circle → M}
    {w z : Fin k → M} {L : Knot.Link (𝓡 3) M l} (h : Manifold3.IsLinkDiagram g k H₁ H₂ α β w z L) :
    Manifold3.IsLinkDiagram g k H₂ H₁ β α w z L.reverse where
  isPointed := ⟨Conjugation.isPointedHeegaardDiagram_exchange h.isPointed.1,
    Conjugation.isPointedHeegaardDiagram_exchange h.isPointed.2⟩
  crosses i := by
    obtain ⟨c, d, s, t, ε, hε, hs, ht, hu⟩ := h.crosses i
    refine ⟨c, d, -s, -t, ε, hε, ?_, ?_, fun u hu' => ?_⟩
    · rw [Knot.Link.reverse_apply, neg_neg, hs]
    · rw [Knot.Link.reverse_apply, neg_neg, ht]
    · obtain ⟨h₁, h₂, h₃, h₄⟩ := hu u hu'
      simp only [Knot.Link.reverse_apply, neg_sub, neg_add, neg_neg, sub_neg_eq_add]
      rw [add_comm u s, add_comm u t, ← sub_eq_add_neg, ← sub_eq_add_neg]
      exact ⟨h₂, h₁, h₄, h₃⟩
  disjoint_basepoints := h.disjoint_basepoints
  carrier_inter := by
    rw [Knot.Link.carrier_reverse, inter_comm H₂]
    exact h.carrier_inter
  lower_arcs := by
    rw [Knot.Link.carrier_reverse]
    exact h.upper_arcs
  upper_arcs := by
    rw [Knot.Link.carrier_reverse]
    exact h.lower_arcs

variable [IsManifold (𝓡 3) ∞ M] {D}

/-- The map `ι` places the diagram `D` in an oriented three-manifold as a diagram of the link `L`,
on the Heegaard splitting `(H₁, H₂)`.  Then `ι` places the dual of `D` there as a diagram of the
reversed link in the manifold with the opposite orientation, on the splitting `(H₂, H₁)`. -/
theorem isLinkDiagram_dual {o : Manifold.Orientation (𝓡 3) M} {H₁ H₂ : Set M} {ι : D.Surface → M}
    {l : ℕ} {L : Knot.Link (𝓡 3) M l}
    (h : IsComplexHeegaardDiagram o D.genus D.k H₁ H₂
      (fun i => ι ∘ D.lower (Fin.cast D.genus_add_k_sub_one i))
      (fun i => ι ∘ D.upper (Fin.cast D.genus_add_k_sub_one i)) (ι ∘ D.w) ι)
    (hL : Manifold3.IsLinkDiagram D.genus D.k H₁ H₂
      (fun i => ι ∘ D.lower (Fin.cast D.genus_add_k_sub_one i))
      (fun i => ι ∘ D.upper (Fin.cast D.genus_add_k_sub_one i)) (ι ∘ D.w) (ι ∘ D.z) L) :
    IsComplexHeegaardDiagram (-o) D.dual.genus D.dual.k H₂ H₁
        (fun i => ι ∘ D.dual.lower (Fin.cast D.dual.genus_add_k_sub_one i))
        (fun i => ι ∘ D.dual.upper (Fin.cast D.dual.genus_add_k_sub_one i)) (ι ∘ D.dual.w) ι ∧
      Manifold3.IsLinkDiagram D.dual.genus D.dual.k H₂ H₁
        (fun i => ι ∘ D.dual.lower (Fin.cast D.dual.genus_add_k_sub_one i))
        (fun i => ι ∘ D.dual.upper (Fin.cast D.dual.genus_add_k_sub_one i)) (ι ∘ D.dual.w)
        (ι ∘ D.dual.z) L.reverse :=
  ⟨{  isPointed := Conjugation.isPointedHeegaardDiagram_exchange h.isPointed
      complexStructure := Reversal.isSurfaceComplexStructure_exchange h.complexStructure
      lower_isSmoothEmbedding := h.upper_isSmoothEmbedding
      upper_isSmoothEmbedding := h.lower_isSmoothEmbedding
      exists_crossing := fun i j s t heq =>
        let ⟨_, hε⟩ := h.exists_crossing j i t s heq.symm
        ⟨_, hε.symm.neg_orientation⟩ }, isLinkDiagram_exchange hL⟩

end Manifold

/-! ### Generators and gradings -/

/-- The components of the link of the dual, as sets of basepoints, are those of the link of the
diagram. -/
def componentEquiv : D.dual.Component ≃ D.Component :=
  Quot.congrRight fun _ _ => exists₂_congr fun _ _ =>
    and_congr_right fun _ => and_congr_right fun _ => or_comm

/-- The generators of the dual are those of the diagram. -/
def generatorEquiv : D.dual.Generator ≃ D.Generator :=
  Equiv.setCongr (inter_comm _ _)

variable {D}

/-- Turning a disc by half a turn makes a class of the diagram one of the dual, with the same Maslov
index. -/
theorem isMaslovIndex_turned {x y : D.Generator}
    (φ : WhitneyClass (torus (range ∘ D.lower)) (torus (range ∘ D.upper))
      (x : SymmetricProductSpace D.Surface D.d) y) (μ : ℤ) :
    IsMaslovIndex (range ∘ D.upper) (range ∘ D.lower) (Duality.classEquiv φ) μ ↔
      IsMaslovIndex (range ∘ D.lower) (range ∘ D.upper) φ μ :=
  Duality.hasClassMaslovIndex_classEquiv_iff (fun _ _ => SymmetricProductSpace.mk_eq_mk_iff _ _)
    D.isCurveFamily_lower D.isCurveFamily_upper D.crosses φ μ

/-- The differences of the Alexander gradings are the same functions of the multiplicities. -/
theorem alexanderDifference_dual (nw nz : Fin D.k → ℤ) (κ : D.dual.Component) :
    D.dual.alexanderDifference nw nz κ = D.alexanderDifference nw nz (componentEquiv D κ) := by
  classical
  have h : ∀ κ' : D.dual.Component, κ' = κ ↔ componentEquiv D κ' = componentEquiv D κ :=
    fun κ' => (componentEquiv D).apply_eq_iff_eq.symm
  exact congrArg₂ (· - ·)
    (Finset.sum_congr (Finset.filter_congr fun j _ => h (D.dual.componentOfZ j)) fun _ _ => rfl)
    (Finset.sum_congr (Finset.filter_congr fun i _ => h (D.dual.componentOfW i)) fun _ _ => rfl)

/-- The relative gradings of the dual are the negatives of those of the diagram. -/
theorem isRelativeGrading_dual {M : D.Generator → ℤ} {A : D.Generator → D.Component → ℚ}
    (h : D.IsRelativeGrading M A) :
    D.dual.IsRelativeGrading (fun x => -M (generatorEquiv D x))
      fun x κ => -A (generatorEquiv D x) (componentEquiv D κ) where
  maslov_sub := by
    rintro x y m ⟨φ, μ, nw, hμ, hw, rfl⟩
    obtain ⟨ψ, rfl⟩ := Duality.classEquiv.surjective φ
    rw [neg_sub_neg]
    exact h.maslov_sub (generatorEquiv D y) (generatorEquiv D x) _ ⟨ψ, μ, nw,
      (isMaslovIndex_turned (x := generatorEquiv D y) (y := generatorEquiv D x) ψ μ).1 hμ,
      fun i => (Duality.hasClassMultiplicity_classEquiv_iff ψ _).1 (hw i), rfl⟩
  alexander_sub x y φ nw nz hw hz κ := by
    obtain ⟨ψ, rfl⟩ := Duality.classEquiv.surjective φ
    rw [neg_sub_neg]
    exact (h.alexander_sub (generatorEquiv D y) (generatorEquiv D x) ψ nw nz
      (fun i => (Duality.hasClassMultiplicity_classEquiv_iff ψ _).1 (hw i))
      (fun j => (Duality.hasClassMultiplicity_classEquiv_iff ψ _).1 (hz j))
      (componentEquiv D κ)).trans (congrArg _ (alexanderDifference_dual (D := D) nw nz κ).symm)

end Published2.LinkFloer.DualSanity
