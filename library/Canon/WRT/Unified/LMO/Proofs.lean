/-
The invariant of Le, Murakami and Ohtsuki determines the unified invariant: proof.
-/
import Canon.Bridge.Proofs.WRT.LMOValues
import Canon.Bridge.Proofs.WRT.UnifiedValue
import Canon.Lemmas.HabiroRing.Injective
import Canon.Lemmas.HabiroRing.TaylorValue
import Canon.WRT.Unified.LMO.Statements
import Canon.WRT.Unified.Proofs.OhtsukiSeries
import Canon.Bridge.Proofs.WRT.LMODetermines

/-!
# The LMO invariant determines the unified invariant: proof
-/

open scoped Manifold ContDiff

namespace WRT

/-- The expansion at `1` of a unified invariant is an Ohtsuki series. -/
theorem IsUnifiedSurgeryValue.isOhtsukiSeries_taylor {M : BordismB.ClosedOrientedManifold 3}
    {J : HabiroRingB} (hJ : IsUnifiedSurgeryValue M.carrier M.orientation J) :
    IsOhtsukiSeries M.carrier M.orientation (HabiroRingB.taylor (1 : ℤ) IsOfFinOrder.one J) := by
  refine ⟨hJ.1, fun p e A hp _ _ hA => ?_⟩
  have hr : 0 < p ^ e := pow_pos hp.pos e
  have hord := orderOf_pow_four hr hA
  have hζ : IsOfFinOrder ((A : ℂ) ^ 4) := orderOf_pos_iff.1 (hord ▸ hr)
  exact ⟨_, hord ▸ (hJ.isValue_iff _ hζ A rfl (hord.symm ▸ hA) _).2 rfl,
    HabiroRingB.eval_sub_sum_taylor_one hζ J⟩

/-- An Ohtsuki series is the expansion at `1` of any unified invariant. -/
theorem IsUnifiedSurgeryValue.eq_taylor {M : BordismB.ClosedOrientedManifold 3}
    {J : HabiroRingB} (hJ : IsUnifiedSurgeryValue M.carrier M.orientation J) {x : PowerSeries ℤ}
    (hx : IsOhtsukiSeries M.carrier M.orientation x) :
    x = HabiroRingB.taylor (1 : ℤ) IsOfFinOrder.one J :=
  PowerSeries.map_injective _ Int.cast_injective
    ((map_eq_map_taylor_of_isOhtsukiSeries_proved M.carrier M.orientation hJ.1).2.2 J x hJ hx)

/-- Homology spheres with one unified invariant have one invariant at every root of unity. -/
theorem IsUnifiedSurgeryValue.exists_value_iff {M M' : BordismB.ClosedOrientedManifold 3}
    {J : HabiroRingB} (hJ : IsUnifiedSurgeryValue M.carrier M.orientation J)
    (hJ' : IsUnifiedSurgeryValue M'.carrier M'.orientation J) (ζ : ℂ) (A : ℂˣ)
    (hζ : IsOfFinOrder ζ) (hA : (A : ℂ) ^ 4 = ζ)
    (hprim : IsPrimitiveRoot (A : ℂ) (4 * orderOf ζ)) :
    ∃ t : ℂ, ∀ s : ℂ, (IsValue (orderOf ζ) A M.carrier M.orientation s ↔ s = t) ∧
      (IsValue (orderOf ζ) A M'.carrier M'.orientation s ↔ s = t) :=
  ⟨_, fun s => ⟨hJ.isValue_iff ζ hζ A hA hprim s, hJ'.isValue_iff ζ hζ A hA hprim s⟩⟩

/-- The invariant of Le, Murakami and Ohtsuki determines the unified invariant.

Route: as in Habiro's Section 1.3. The unified invariant exists and interpolates the invariants
(`WRT.exists_isUnifiedSurgeryValue`, `WRT.IsUnifiedSurgeryValue.isValue_iff`, his Theorem 1.2), its
expansion at `1` is the Ohtsuki series (`map_eq_map_taylor_of_isOhtsukiSeries_proved`, his Theorem
12.6), and one expansion determines it (`HabiroRingB.taylor_injective`, Theorem 5.2 of his
*Cyclotomic completions of polynomial rings*). Departure: Ohtsuki's theorem that the LMO invariant
determines the series is used in the form that it determines the invariants at all roots of unity
(`forall_isValue_iff_of_omegaSeries_eq`, from
`Canon.QuantumInvariant.lmoInvariant_determines_unifiedWRTInvariant_proved`, which rests on the
universality of the LMO invariant). -/
theorem isUnifiedInvariant_eq_of_lmo_eq_proved (M M' : BordismB.ClosedOrientedManifold 3)
    (hM : Manifold3.IsIntegralHomologySphere (𝓡 3) M.carrier)
    (hM' : Manifold3.IsIntegralHomologySphere (𝓡 3) M'.carrier) :
    (∃ (k : ℕ) (L : Knot.IntFramedLink (𝓡 3) (EuclideanSpace ℝ (Fin 3)) k),
        L.toLink.IsMorse ∧ Kirby.IsSurgery L.toSphere M.carrier M.orientation) ∧
      (∃ (k' : ℕ) (L' : Knot.IntFramedLink (𝓡 3) (EuclideanSpace ℝ (Fin 3)) k'),
        L'.toLink.IsMorse ∧ Kirby.IsSurgery L'.toSphere M'.carrier M'.orientation) ∧
      (∃ J : HabiroRingB, IsUnifiedSurgeryValue M.carrier M.orientation J) ∧
      (∃ J' : HabiroRingB, IsUnifiedSurgeryValue M'.carrier M'.orientation J') ∧
      (∃ x : PowerSeries ℤ, IsOhtsukiSeries M.carrier M.orientation x) ∧
      (∃ x' : PowerSeries ℤ, IsOhtsukiSeries M'.carrier M'.orientation x') ∧
      (∀ (ξ : ℂ) (hξ : IsOfFinOrder ξ) (J J' : HabiroRingB),
        IsUnifiedSurgeryValue M.carrier M.orientation J →
        IsUnifiedSurgeryValue M'.carrier M'.orientation J' →
        HabiroRingB.taylor ξ hξ J = HabiroRingB.taylor ξ hξ J' →
        J = J' ∧
        ∀ (ζ : ℂ) (A : ℂˣ), IsOfFinOrder ζ → (A : ℂ) ^ 4 = ζ →
          IsPrimitiveRoot (A : ℂ) (4 * orderOf ζ) →
            ∃ t : ℂ, ∀ s : ℂ, (IsValue (orderOf ζ) A M.carrier M.orientation s ↔ s = t) ∧
              (IsValue (orderOf ζ) A M'.carrier M'.orientation s ↔ s = t)) ∧
      (∀ (J J' : HabiroRingB) (x x' : PowerSeries ℤ),
        IsUnifiedSurgeryValue M.carrier M.orientation J →
        IsUnifiedSurgeryValue M'.carrier M'.orientation J' →
        IsOhtsukiSeries M.carrier M.orientation x →
        IsOhtsukiSeries M'.carrier M'.orientation x' → (J = J' ↔ x = x')) ∧
      ∀ (k k' : ℕ) (L : Knot.IntFramedLink (𝓡 3) (EuclideanSpace ℝ (Fin 3)) k)
          (L' : Knot.IntFramedLink (𝓡 3) (EuclideanSpace ℝ (Fin 3)) k')
          (hL : L.toLink.IsMorse) (hL' : L'.toLink.IsMorse)
          (hS : Kirby.IsSurgery L.toSphere M.carrier M.orientation)
          (hS' : Kirby.IsSurgery L'.toSphere M'.carrier M'.orientation),
        LMO.omegaSeries M L hL hS = LMO.omegaSeries M' L' hL' hS' →
        (∀ x x' : PowerSeries ℤ, IsOhtsukiSeries M.carrier M.orientation x →
          IsOhtsukiSeries M'.carrier M'.orientation x' → x = x') ∧
        (∀ J J' : HabiroRingB, IsUnifiedSurgeryValue M.carrier M.orientation J →
          IsUnifiedSurgeryValue M'.carrier M'.orientation J' → J = J') ∧
        ∀ (ζ : ℂ) (A : ℂˣ), IsOfFinOrder ζ → (A : ℂ) ^ 4 = ζ →
          IsPrimitiveRoot (A : ℂ) (4 * orderOf ζ) →
            ∃ t : ℂ, ∀ s : ℂ, (IsValue (orderOf ζ) A M.carrier M.orientation s ↔ s = t) ∧
              (IsValue (orderOf ζ) A M'.carrier M'.orientation s ↔ s = t) := by
  obtain ⟨J₀, hJ₀⟩ := exists_isUnifiedSurgeryValue M.carrier M.orientation hM
  obtain ⟨J₀', hJ₀'⟩ := exists_isUnifiedSurgeryValue M'.carrier M'.orientation hM'
  have heq : ∀ (J J' : HabiroRingB) (x x' : PowerSeries ℤ),
      IsUnifiedSurgeryValue M.carrier M.orientation J →
      IsUnifiedSurgeryValue M'.carrier M'.orientation J' →
      IsOhtsukiSeries M.carrier M.orientation x →
      IsOhtsukiSeries M'.carrier M'.orientation x' → (J = J' ↔ x = x') :=
    fun J J' x x' hJ hJ' hx hx' => by
      rw [hJ.eq_taylor hx, hJ'.eq_taylor hx']
      exact (HabiroRingB.taylor_injective IsOfFinOrder.one).eq_iff.symm
  refine ⟨LMO.exists_isMorse_isSurgery M hM, LMO.exists_isMorse_isSurgery M' hM', ⟨J₀, hJ₀⟩,
    ⟨J₀', hJ₀'⟩, ⟨_, hJ₀.isOhtsukiSeries_taylor⟩, ⟨_, hJ₀'.isOhtsukiSeries_taylor⟩,
    fun ξ hξ J J' hJ hJ' h => ?_, heq, fun k k' L L' hL hL' hS hS' h => ?_⟩
  · obtain rfl := HabiroRingB.taylor_injective hξ h
    exact ⟨rfl, hJ.exists_value_iff hJ'⟩
  have hv := forall_isValue_iff_of_omegaSeries_eq M M' hM hM' h
  have hsame : ∀ J J' : HabiroRingB, IsUnifiedSurgeryValue M.carrier M.orientation J →
      IsUnifiedSurgeryValue M'.carrier M'.orientation J' → J = J' := fun J J' hJ hJ' =>
    HabiroRingB.taylor_injective IsOfFinOrder.one <| hJ'.eq_taylor
      ⟨hM', fun p e A hp hodd he hA =>
        let ⟨t, ht, hx⟩ := hJ.isOhtsukiSeries_taylor.2 p e A hp hodd he hA
        ⟨t, (hv (p ^ e) A (pow_pos hp.pos e) hA t).1 ht, hx⟩⟩
  refine ⟨fun x x' hx hx' => (heq J₀ J₀' x x' hJ₀ hJ₀' hx hx').1 (hsame _ _ hJ₀ hJ₀'), hsame, ?_⟩
  obtain rfl := hsame _ _ hJ₀ hJ₀'
  exact hJ₀.exists_value_iff hJ₀'

end WRT
