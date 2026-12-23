import Canon.Other.Proofs.Lemmas.StableHomotopy.BorelExactness
import Canon.Other.Proofs.Lemmas.StableHomotopy.Orthogonality

/-!
# Detection of a class along a map onto a fixed bottom group

Let the group fix the bottom group of `X` in degree `m` and the group of `S` one degree higher,
and let no nonzero class of degree `m + 1` of the target be fixed. A map from `X` onto the bottom
group of `S` then detects the classes of maps from `S` to a target without stable homotopy above
`m + 1`: in the cone, of bottom degree `m + 1`, an equivariant homomorphism to the target is zero
on the group of `S`, hence invariant, hence zero.
-/

noncomputable section

namespace Canon

namespace StableHomotopy

open scoped Topology
open CategoryTheory Spectrum Topology.Homotopy
open StableSymmetryType.Splitting (trivialBorelMap)

variable {G : Type} [Group G] [Finite G] {X S T : BorelSpectrum G} {m : ℕ}

/-- An equivariant homomorphism from the first group of the cone to a group without nonzero fixed
classes is zero when the group fixes the two groups that bound it. -/
theorem eq_zero_of_fixed_cofibre (κ : X ⟶ S) {k : ℤ}
    (hX : ∀ g c, stableHomotopyMap (show X.V ⟶ X.V from X.ρ g) (k - 1) c = c)
    (hS : ∀ g c, stableHomotopyMap (show S.V ⟶ S.V from S.ρ g) k c = c)
    (hT : ∀ c : T.V.StableHomotopyGroup k,
      (∀ g, stableHomotopyMap (show T.V ⟶ T.V from T.ρ g) k c = c) → c = 0)
    (f : (borelCofibre κ).V.StableHomotopyGroup k →+ T.V.StableHomotopyGroup k)
    (hf : ∀ g c, f (stableHomotopyMap
        (show (borelCofibre κ).V ⟶ (borelCofibre κ).V from (borelCofibre κ).ρ g) k c) =
      stableHomotopyMap (show T.V ⟶ T.V from T.ρ g) k (f c)) : f = 0 := by
  have h₀ : ∀ s : S.V.StableHomotopyGroup k, f (stableHomotopyMap (cofibreInclusion κ.hom) k s) = 0 :=
    fun s => hT _ fun g => by
      refine (hf g _).symm.trans (congrArg f ?_)
      exact (stableHomotopyMap_square (φ := cofibreInclusion κ.hom)
        (b := show (borelCofibre κ).V ⟶ (borelCofibre κ).V from (borelCofibre κ).ρ g)
        (a := show S.V ⟶ S.V from S.ρ g) (φ' := cofibreInclusion κ.hom)
        ((borelCofibreInclusion κ).comm g).symm k s).trans
          (congrArg (stableHomotopyMap (cofibreInclusion κ.hom) k) (hS g s))
  refine AddMonoidHom.ext fun c => hT (f c) fun g => (hf g c).symm.trans ?_
  let c' := stableHomotopyMap
    (show (borelCofibre κ).V ⟶ (borelCofibre κ).V from (borelCofibre κ).ρ g) k c
  have hb : cofibreBoundary κ.hom k c' = cofibreBoundary κ.hom k c := by
    refine (cofibreBoundary_natural (show X.V ⟶ X.V from X.ρ g) (show S.V ⟶ S.V from S.ρ g)
      (κ.comm g).symm c).trans ?_
    refine (X.V.shiftHomotopyEquiv 1 k).injective ?_
    show X.V.ofShift 1 k _ = X.V.ofShift 1 k _
    rw [ofShift_shiftMap]
    exact hX g _
  obtain ⟨s, hs⟩ := exists_cofibreInclusion_eq_of_boundary_eq_zero κ.hom (c' - c)
    (((cofibreBoundary κ.hom k).map_sub c' c).trans (sub_eq_zero.2 hb))
  have e := h₀ s
  rw [hs, map_sub, sub_eq_zero] at e
  exact e

/-- A map onto a fixed bottom group detects the classes of maps to a target without stable
homotopy above the next degree and without nonzero fixed classes there, when the group also fixes
the next group of the source. -/
theorem eq_trivial_of_comp_eq_trivial (κ : X ⟶ S) (u : BorelHomotopyClasses S T)
    (hX : ∀ k < (m : ℤ), Subsingleton (X.V.StableHomotopyGroup k))
    (hS : ∀ k < (m : ℤ), Subsingleton (S.V.StableHomotopyGroup k))
    (hκ : Function.Surjective (stableHomotopyMap κ.hom m))
    (hXfix : ∀ g c, stableHomotopyMap (show X.V ⟶ X.V from X.ρ g) m c = c)
    (hSfix : ∀ g c, stableHomotopyMap (show S.V ⟶ S.V from S.ρ g) (m + 1) c = c)
    (hT : ∀ k > (m : ℤ) + 1, Subsingleton (T.V.StableHomotopyGroup k))
    (hTfix : ∀ c : T.V.StableHomotopyGroup ((m : ℤ) + 1),
      (∀ g, stableHomotopyMap (show T.V ⟶ T.V from T.ρ g) ((m : ℤ) + 1) c = c) → c = 0)
    (h : (borelEquivalences G).Q.map κ ≫ u =
      (borelEquivalences G).Q.map (trivialBorelMap X T)) :
    u = (borelEquivalences G).Q.map (trivialBorelMap S T) := by
  obtain ⟨v, hv⟩ := exists_factor_borelCofibreInclusion κ u h
  have hK : ∀ k < ((m + 1 : ℕ) : ℤ), Subsingleton ((borelCofibre κ).V.StableHomotopyGroup k) :=
    fun k hk => by
      refine Spectrum.subsingleton_cofibre κ.hom ?_
        fun a b _ => (hX (k - 1) (by push_cast at hk; omega)).elim a b
      rcases (show k < (m : ℤ) ∨ k = m by push_cast at hk; omega) with hk' | rfl
      · exact fun c => ⟨.mk ⟨(-k).toNat, k.toNat, by omega, GenLoop.const⟩,
          (hS k hk').elim _ _⟩
      · exact hκ
  have hV := subsingleton_borelClasses_of_hom (m := m + 1) hK
    (fun k hk => hT k (by push_cast at hk; omega)) fun f hf =>
      eq_zero_of_fixed_cofibre κ
        (fun g c => by
          revert c
          rw [add_sub_cancel_right]
          exact hXfix g)
        hSfix hTfix f hf
  rw [← hv, hV.elim v ((borelEquivalences G).Q.map (trivialBorelMap _ T)),
    comp_Q_trivialBorelMap]

end StableHomotopy

end Canon

end
