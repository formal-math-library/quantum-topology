/-
Tests for the Homfly satellite invariants of framed links.
-/
import Canon.Homfly.FramedPolynomial.Sanity
import Canon.Homfly.SymmetricColoured
import Canon.Lemmas.Homfly.PlaneValue.Twist
import Canon.Lemmas.Homfly.Satellite.CoreValue
import Canon.Lemmas.Homfly.Satellite.TubeExistence
import Canon.Lemmas.Homfly.Satellite.TubeUnique
import Canon.Lemmas.Homfly.Satellite.UprightCompanion
import Canon.Lemmas.Links3.Braid.SatelliteConj
import Canon.Published2.HomflySatellite

/-!
# Tests for the Homfly satellite invariants

Every framed link with patterns has exactly one invariant.  With the core circles as patterns it is
the framed Homfly polynomial of the link, with empty patterns it is `1`, and it is linear in each
pattern.  For a closed braid decorated by closed braids it is the value of the closure of the
satellite word, and for closed idempotents it is the invariant of the coloured link.
-/

namespace Published2.HomflySatellite.Sanity

open Homfly Set
open scoped Manifold

section Ring

variable {R : Type*} [CommRing R] {x v : Rˣ} {z : R} {k : ℕ}
  {L : Knot.FramedLink (EuclideanSpace ℝ (Fin 3)) k} {Q : Fin k → ClosedSkein Annulus.region x v z}

/-- The framed Homfly polynomial and the tubes do not matter. -/
theorem isValue_iff {X : ClosedSkein (univ : Set ℂ) x v z →ₗ[R] R}
    (hX : IsFramedHomflyPolynomial x v z X)
    {E : Fin k → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)} (hE : IsTubularFamily L E)
    {y : R} : IsValue x v z L Q y ↔ X (ClosedSkein.pushMap hE.isEmbeddingFamily x v z Q) = y := by
  refine ⟨?_, fun h => ⟨X, hX, E, hE, h⟩⟩
  rintro ⟨X', hX', E', hE', rfl⟩
  have h : X = X' := LinearMap.ext fun a => by
    conv_rhs => rw [← hX.2 a, map_smul, hX'.1, smul_eq_mul, mul_one]
  rw [h, hE.pushMap_eq hE']

/-- There is at most one invariant. -/
theorem isValue_unique {y y' : R} (h : IsValue x v z L Q y) (h' : IsValue x v z L Q y') :
    y = y' := by
  obtain ⟨X, hX, E, hE, rfl⟩ := h
  exact (isValue_iff hX hE).1 h'

/-- For an invertible `z` every framed link with patterns has an invariant. -/
theorem exists_isValue (hz : IsUnit z) (L : Knot.FramedLink (EuclideanSpace ℝ (Fin 3)) k)
    (Q : Fin k → ClosedSkein Annulus.region x v z) : ∃ y, IsValue x v z L Q y := by
  obtain ⟨E, hE⟩ := exists_isTubularFamily L
  obtain ⟨X, hX⟩ := FramedPolynomialSanity.exists_form x v hz
  exact ⟨_, X, hX, E, hE, rfl⟩

/-- With the core circles as patterns it is the framed Homfly polynomial of the link. -/
theorem isValue_core {X : ClosedSkein (univ : Set ℂ) x v z →ₗ[R] R}
    (hX : IsFramedHomflyPolynomial x v z X) (L : Knot.FramedLink (EuclideanSpace ℝ (Fin 3)) k) :
    IsValue x v z L (fun _ => Annulus.braidClosure x v z (1 : _root_.Braid.BraidGroup 1))
      (X (ClosedSkein.mk x v z (ofFramedLink L))) := by
  obtain ⟨E, hE⟩ := exists_isTubularFamily L
  rw [isValue_iff hX hE, pushMap_core_eq_mk x v z hE _ (points_ofFramedLink L)]

/-- With empty patterns it is `1`. -/
theorem isValue_empty (hz : IsUnit z) (L : Knot.FramedLink (EuclideanSpace ℝ (Fin 3)) k) :
    IsValue x v z L (fun _ => ClosedSkein.mk x v z (ClosedLink.empty _)) 1 := by
  obtain ⟨E, hE⟩ := exists_isTubularFamily L
  have h : ClosedSkein.pushMap hE.isEmbeddingFamily x v z
      (fun _ => ClosedSkein.mk x v z (ClosedLink.empty Annulus.region)) =
        ClosedSkein.mk x v z (ClosedLink.empty univ) := by
    rw [ClosedSkein.pushMap_mk]
    refine congrArg (fun q => ClosedSkein.proj univ x v _ (Finsupp.single q 1))
      (IsSurfaceTangle.mk_eq_of_points_eq _ _ ?_)
    refine (hE.isEmbeddingFamily.points_pushUnion fun _ => (ClosedLink.empty _).2).trans ?_
    simp [ClosedLink.empty, FramedCurves.points]
  obtain ⟨X, hX⟩ := FramedPolynomialSanity.exists_form x v hz
  rw [isValue_iff hX hE, h, hX.1]

/-- It is linear in each pattern. -/
theorem isValue_update {i : Fin k} {a b : ClosedSkein Annulus.region x v z} {y y' : R}
    (ha : IsValue x v z L (Function.update Q i a) y)
    (hb : IsValue x v z L (Function.update Q i b) y')
    (r : R) : IsValue x v z L (Function.update Q i (r • a + b)) (r * y + y') := by
  obtain ⟨X, hX, E, hE, rfl⟩ := ha
  obtain rfl := (isValue_iff hX hE).1 hb
  rw [isValue_iff hX hE, MultilinearMap.map_update_add, MultilinearMap.map_update_smul, map_add,
    map_smul, smul_eq_mul]

/-- Further positive turns of the framings of a closed braid multiply its polynomial by powers of
`x v⁻¹`. -/
theorem isValue_twist {n : ℕ} {w : List (Fin (n - 1) × Bool)} {b : Fin k → Fin n}
    {L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) k}
    (hL : _root_.Braid.IsClosedBraidFrom w b L) (hb : _root_.Braid.IsBraided L) (a : Fin k → ℤ)
    {y : R}
    (h : IsValue x v z (_root_.Braid.upright L hb)
      (fun _ => Annulus.braidClosure x v z (1 : _root_.Braid.BraidGroup 1)) y) :
    IsValue x v z ((_root_.Braid.upright L hb).twist a)
      (fun _ => Annulus.braidClosure x v z (1 : _root_.Braid.BraidGroup 1))
      (((x * v⁻¹) ^ ∑ i, a i : Rˣ) * y) := by
  obtain ⟨X, hX, -⟩ := id h
  rw [isValue_unique h (isValue_core hX _)]
  convert isValue_core hX _
  rw [← smul_eq_mul, ← map_smul]
  refine congrArg X (.trans ?_ (proj_ofFramedLink_twist x v z hL hb a).symm)
  rw [← mk_ofFramedLink_upright hL hb]
  rfl

/-- The satellite of a closed braid by closed braids has the polynomial of another closed braid,
that of the satellite word, in which the pattern of a component is inserted where it starts. -/
theorem isValue_closedBraid {n m : ℕ} {w : List (Fin (n - 1) × Bool)} {b : Fin k → Fin n}
    {L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) k}
    (hL : _root_.Braid.IsClosedBraidFrom w b L) (hb : _root_.Braid.IsBraided L) {c : Fin n → ℕ}
    (hc : ∀ j, c (_root_.Braid.strandPerm w j) = c j) {u : ∀ j, List (Fin (c j - 1) × Bool)}
    (hu : ∀ j ∉ range b, u j = []) {b' : Fin m → Fin (∑ j, c j)}
    {L' : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) m}
    (hL' : _root_.Braid.IsClosedBraidFrom (Braid.satelliteWord c u w) b' L')
    (hb' : _root_.Braid.IsBraided L') {y : R} :
    IsValue x v z (_root_.Braid.upright L hb) (fun i => Annulus.braidClosure x v z
        (_root_.Braid.BraidGroup.mk (c (b i)) (FreeGroup.mk (u (b i))))) y ↔
      IsValue x v z (_root_.Braid.upright L' hb')
        (fun _ => Annulus.braidClosure x v z (1 : _root_.Braid.BraidGroup 1)) y := by
  set g := fun j => _root_.Braid.BraidGroup.mk (c j) (FreeGroup.mk (u j))
  have hw := Braid.mk_satelliteWord_ofFn
    (fun i i' h => (hL.1 (b i')).unique (by rw [h]) (.refl _ _)) hu w
  have key : ∀ {E E'} (hE : IsTubularFamily (_root_.Braid.upright L hb) E)
      (hE' : IsTubularFamily (_root_.Braid.upright L' hb') E'),
      ClosedSkein.pushMap hE.isEmbeddingFamily x v z
        (fun i => Annulus.braidClosure x v z (g (b i))) =
        ClosedSkein.pushMap hE'.isEmbeddingFamily x v z
          fun _ => Annulus.braidClosure x v z (1 : _root_.Braid.BraidGroup 1) := by
    intro E E' hE hE'
    rw [pushMap_core_eq_mk x v z hE' _ (points_ofFramedLink _)]
    have e := exists_pushMap_closureLin_of_isotopicB_upright x v z hE hL (.refl _) c hc rfl
      fun i => MonoidAlgebra.single (g (b i)) 1
    simp only [Annulus.closureLin_single, one_smul, MonoidAlgebra.mapDomainAlgHom_apply,
      MonoidAlgebra.mapDomain_single] at e
    have e' : (List.ofFn fun i => MonoidAlgebra.single (M := _root_.Braid.BraidGroup (∑ j, c j))
        (_root_.Braid.BraidGroup.shiftHom (_root_.Braid.cableOffset c (Equiv.refl _) (b i))
          (_root_.Braid.cableOffset_add_le rfl _ _) (g (b i))) (1 : R)).prod *
        MonoidAlgebra.single (_root_.Braid.cableBraid c rfl w (Equiv.refl _)) 1 =
          MonoidAlgebra.single (_root_.Braid.BraidGroup.mk _
            (FreeGroup.mk (Braid.satelliteWord c u w))) 1 := by
      simp only [Braid.cableOffset_refl]
      refine .trans ?_ (congrArg (MonoidAlgebra.of R _) hw.symm)
      rw [map_mul, map_list_prod, List.map_ofFn]
      rfl
    rw [e, e', Annulus.closureLin_single, one_smul, pushMap_eq_proj_of_id mem_interior_univ,
      ← mk_ofFramedLink_upright hL' hb']
    rfl
  constructor
  · rintro ⟨X, hX, E, hE, rfl⟩
    obtain ⟨E', hE'⟩ := exists_isTubularFamily (_root_.Braid.upright L' hb')
    exact ⟨X, hX, E', hE', congrArg X (key hE hE').symm⟩
  · rintro ⟨X, hX, E', hE', rfl⟩
    obtain ⟨E, hE⟩ := exists_isTubularFamily (_root_.Braid.upright L hb)
    exact ⟨X, hX, E, hE, congrArg X (key hE hE')⟩

end Ring

section Field

variable {K : Type*} [Field K] (x v s : Kˣ)

/-- With closed idempotents as patterns it is the value that defines the coloured invariants. -/
theorem isSatelliteValue_iff (hs : s ≠ s⁻¹) {k : ℕ}
    {L : Knot.FramedLink (EuclideanSpace ℝ (Fin 3)) k} {μ : YoungDiagram} {y : K} :
    IsSatelliteValue x v s L μ y ↔
      ∃ Q, Annulus.IsIdempotentClosure x v s μ Q ∧ IsValue x v _ L (fun _ => Q) y := by
  have hz : IsUnit ((s : K) - ↑s⁻¹) := (sub_ne_zero.2 fun h => hs (Units.ext h)).isUnit
  obtain ⟨X₀, hX₀⟩ := FramedPolynomialSanity.exists_form x v hz
  constructor
  · rintro ⟨E, hE, Q, X, hQ, h1, rfl⟩
    refine ⟨Q, hQ, (isValue_iff hX₀ hE).2 ?_⟩
    rw [← hX₀.2 (ClosedSkein.pushMap _ _ _ _ _), map_smul, map_smul, h1, hX₀.1]
  · rintro ⟨Q, hQ, X, hX, E, hE, rfl⟩
    exact ⟨E, hE, Q, X, hQ, hX.1, rfl⟩

end Field

end Published2.HomflySatellite.Sanity
