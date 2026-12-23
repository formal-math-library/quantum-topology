/-
Tests for the homeomorphism of link complements induced by an ambient isotopy.
-/
import Canon.Lemmas.Links3.Topology.AmbientIsotopy
import Canon.Published3.Knot.ComplementHomeomorph
import Canon.Published3.Knot.MovedLink.Sanity

/-!
# Tests for `Published2.AmbientIsotopy.complementHomeomorph`

* Its values; the constant isotopy gives the identity, and composites and inverses of isotopies
  give composites and inverses.
* The complements of ambient isotopic links are homeomorphic.
* Example: a translation carries the centre of the unit circle to the centre of the moved circle.
-/

namespace Published2.ComplementHomeomorphSanity

open scoped Manifold ContDiff

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [T2Space M] {n : ℕ} {L L' L'' : Knot.Link I M n}

/-- A point of the complement is carried along by the isotopy, up to the time `1`. -/
theorem coe_complementHomeomorph (ψ : AmbientIsotopy I M) (h : ψ.stage 1 '' L.carrier = L'.carrier)
    (x : L.complement) : (ψ.complementHomeomorph h x : M) = ψ.stage 1 x :=
  rfl

/-- The inverse homeomorphism moves the points back. -/
theorem coe_complementHomeomorph_symm (ψ : AmbientIsotopy I M)
    (h : ψ.stage 1 '' L.carrier = L'.carrier) (y : L'.complement) :
    ((ψ.complementHomeomorph h).symm y : M) = (ψ.stage 1).symm y :=
  rfl

/-- The constant isotopy induces the identity. -/
theorem complementHomeomorph_refl (h) :
    (AmbientIsotopy.refl I M).complementHomeomorph (L := L) (L' := L) h = Homeomorph.refl _ :=
  rfl

/-- A composite of two isotopies induces the composite of their homeomorphisms. -/
theorem complementHomeomorph_trans (φ ψ : AmbientIsotopy I M)
    (h : φ.stage 1 '' L.carrier = L'.carrier) (h' : ψ.stage 1 '' L'.carrier = L''.carrier) (h'') :
    (φ.trans ψ).complementHomeomorph h'' =
      (φ.complementHomeomorph h).trans (ψ.complementHomeomorph h') :=
  Homeomorph.ext fun x => Subtype.ext (AmbientIsotopyOperationsSanity.trans_stage φ ψ 1 x)

/-- **The complement is an invariant**: the complements of ambient isotopic links are
homeomorphic. -/
theorem nonempty_homeomorph [FiniteDimensional ℝ E] [I.Boundaryless] [IsManifold I ∞ M]
    (h : Knot.SmoothAmbientIsotopic I (fun p : Fin n × ℝ => L p.1 p.2) (fun p => L' p.1 p.2)) :
    Nonempty (L.complement ≃ₜ L'.complement) := by
  obtain ⟨ψ, rfl⟩ := (MovedLinkSanity.smoothAmbientIsotopic_iff_exists_movedLink L L').1 h
  exact ⟨ψ.complementHomeomorph (MovedLinkSanity.carrier_movedLink ψ L).symm⟩

/-- Example: the translations with velocity `(0, 0, 2)` carry the unit circle of the plane `z = 0`
to the unit circle of the plane `z = 2`, and its centre to the centre of that circle. -/
theorem complementHomeomorph_unknot
    {L' : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1} (h)
    (x : Knot.unknot.complement) (hx : x.1 = 0) :
    ((AmbientIsotopy.translation id contDiff_id rfl !₂[(0 : ℝ), 0, 2]).complementHomeomorph
      (L := Knot.unknot) (L' := L') h x).1 = !₂[0, 0, 2] := by
  change x.1 + id (1 : ℝ) • _ = _
  rw [hx, zero_add, id, one_smul]

end Published2.ComplementHomeomorphSanity
