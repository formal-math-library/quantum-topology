/-
Milnor's invariants of string links are of finite type, proved.
-/
import Canon.Lemmas.Kontsevich.MilnorFiniteType.ResolutionFamily
import Canon.Tangle.MilnorInvariant.Statements

/-!
# Milnor's invariants of string links are of finite type: proof

Longitude words exist, the value they give is unique and invariant under isotopy, and on the
resolutions of a singular string link its alternating sum vanishes.
-/

namespace TangleB

/-- **Milnor invariants of string links are of finite type**, proved.

Route: the proofs of Bar-Natan and of Lin, which the source cites, are not followed.  Departure:
neither Stallings' theorem nor the Wirtinger presentation of the group of the string link is used.
Instead, words exist since the meridians generate the group modulo commutators
(`TangleB.IsStringLink.exists_isZeroFramedLongitudeWord`), and their coefficients are compared
through the holonomy homomorphisms of nearby Morse string links
(`Kontsevich.Milnor.exists_holonomyHom_of_isMorse`), which gives uniqueness
(`TangleB.IsStringLink.IsMilnorInvariant.eq`) and isotopy invariance
(`TangleB.IsStringLink.IsMilnorInvariant.eq_of_fixedEndIsotopic`).  On the cube of resolutions a
coefficient of degree `d` of the holonomies of loops has degree below `d`, as loops around the
branches before and after a double point have conjugate values; so the Magnus coefficients of the
longitudes have degree at most their length, and their alternating sum vanishes
(`TangleB.SingularStringLink.sum_milnorValue_eq_zero`). -/
theorem isVassilievStringLinkInvariant_milnorInvariant_proved {m k : ℕ} (_hm : 1 ≤ m) (hk : 1 ≤ k)
    (p : Fin m → ℝ) (i : Fin k → Fin m) (j : Fin m) :
    (∀ (T : TangleB m 0) (hT : T.IsStringLink p),
      (∀ q, ∃ w, hT.IsZeroFramedLongitudeWord q j w) ∧
        ∃! μ : ℤ, hT.IsMilnorInvariant (List.ofFn i) j μ) ∧
    ∃ v : TangleB m 0 → ℤ,
      (∀ (T : TangleB m 0) (hT : T.IsStringLink p),
        hT.IsMilnorInvariant (List.ofFn i) j (v T)) ∧
      ∀ h : ℝ, IsVassilievStringLinkInvariant p h k v := by
  classical
  have hne : List.ofFn i ≠ [] := by
    simp only [ne_eq, List.ofFn_eq_nil_iff]
    omega
  have hex : ∀ (T : TangleB m 0) (hT : T.IsStringLink p),
      ∃ μ : ℤ, hT.IsMilnorInvariant (List.ofFn i) j μ := fun T hT => by
    obtain ⟨w, hw⟩ := hT.exists_isZeroFramedLongitudeWord (List.ofFn i).length j
    exact ⟨_, hne, _, w, le_rfl, hw, rfl⟩
  choose μ hμ using hex
  have hv : ∀ (T : TangleB m 0) (hT : T.IsStringLink p), hT.IsMilnorInvariant (List.ofFn i) j
      (if h : T.IsStringLink p then μ T h else 0) := fun T hT => by
    rw [dif_pos hT]
    exact hμ T hT
  refine ⟨fun T hT => ⟨fun q => hT.exists_isZeroFramedLongitudeWord q j, μ T hT, hμ T hT,
    fun ν hν => hν.eq (hμ T hT)⟩, fun T => if h : T.IsStringLink p then μ T h else 0, hv,
    fun h => ⟨fun L L' hL hL' _ hiso => ?_, fun d K T hd _ hres => ?_⟩⟩
  · exact (hv L hL).eq_of_fixedEndIsotopic (hv L' hL')
      (fun T hT => hT.exists_isZeroFramedLongitudeWord _ j) hiso
  · obtain ⟨F, -, hT⟩ := id hres
    simp only [smul_eq_mul]
    exact SingularStringLink.sum_milnorValue_eq_zero hres (fun ε => (hT ε).1)
      (by rwa [List.length_ofFn]) (fun ε => hv (T ε) (hT ε).1)

end TangleB
