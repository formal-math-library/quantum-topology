import Canon.Lemmas.SmallIndexSubfactors.CatalanWalks
import Canon.Lemmas.SmallIndexSubfactors.SpinOne.Objects
import Canon.Lemmas.SmallIndexSubfactors.StandardInvariantClass
import Canon.Lemmas.Subfactor.Connection.Model
import Canon.Lemmas.Subfactor.SectorModel.Subfactor
import Canon.Subfactor.ADE.Proofs.BimodPowerHom
import Canon.Subfactor.SmallIndex.Proofs.StandardInvariant
import Canon.Subfactor.SmallIndex.Proofs.TemperleyLiebJones

/-!
# The subfactor of spin one of quantum `SU(2)` at level `5`

The spin-one connection on the path `A₆` gives an inclusion of hyperfinite factors of index
`(c ^ 2 - 1) ^ 2`, `c = 2 cos (π / 7)`, in `(5, 21/4]`. The morphisms from the unit into the
powers of its bimodule are loops of the connection, so `A 0 1` is scalar and `A 0 2` has dimension
three: the inclusion is irreducible and not Temperley–Lieb–Jones.

## Main statement

* `SmallIndexSubfactors.exists_irreducible_index_spinOne`
-/

open CategoryTheory MonoidalCategory Subfactor Module
open VonNeumannAlgebra (jonesIndex)
open scoped ENNReal

namespace SmallIndexSubfactors

universe u v w v' w'

open SpinOne

/-- A monoidal functor carries powers to powers. -/
theorem nonempty_map_objPow {C : Type w} [Category.{v} C] [MonoidalCategory C] {D : Type w'}
    [Category.{v'} D] [MonoidalCategory D] (Φ : C ⥤ D) [Φ.Monoidal] {a : C} {G : D}
    (e : Φ.obj a ≅ G) : ∀ k, Nonempty (Φ.obj (objPow a k) ≅ objPow G k)
  | 0 => ⟨(Functor.Monoidal.εIso Φ).symm⟩
  | k + 1 =>
    let ⟨i⟩ := nonempty_map_objPow Φ e k
    ⟨(Functor.Monoidal.μIso Φ _ _).symm ≪≫ MonoidalCategory.tensorIso i e⟩

/-- **The spin-one subfactor**: irreducible, of index `(c ^ 2 - 1) ^ 2` in `(5, 21/4]`, not
Temperley–Lieb–Jones, with `A 0 2` of dimension three in every standard invariant. -/
theorem exists_irreducible_index_spinOne :
    ∃ (H : Type u) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℂ H) (_ : CompleteSpace H)
      (N M : VonNeumannAlgebra H), N.IsIIOneFactor ∧ M.IsIIOneFactor ∧ IsIrreducible N M ∧
        jonesIndex N M = ENNReal.ofReal ((root ^ 2 - 1) ^ 2) ∧
        5 < jonesIndex N M ∧ jonesIndex N M ≤ ENNReal.ofReal (21 / 4) ∧
        ¬ IsTemperleyLiebJones N M ∧
        ∀ (𝔄 : Type) [Ring 𝔄] [StarRing 𝔄] [Algebra ℂ 𝔄] [StarModule ℂ 𝔄]
          (G : CommutingSquareLattice 𝔄),
          IsStandardInvariant N M G → finrank ℂ (G.alg 0 2) = 3 := by
  obtain ⟨hl, hu⟩ := root_bounds
  obtain ⟨S⟩ := connection.nonempty_sectorModel isConnected_graph
    (lt_of_lt_of_le (by norm_num) hl)
  let _ : MonObj algebraObj := connection.monObj
  have hfin := Connection.finite_hom isConnected_graph
  obtain ⟨H, _, _, _, N, R, hNR, hN, hR, -, hidx₀, Φ, _, _, _, _, _, ⟨em⟩⟩ :=
    SectorModel.exists_subfactor.{u} S hfin finrank_unit_hom_algebraObj.le
  have hidx : jonesIndex N R = ENNReal.ofReal ((root ^ 2 - 1) ^ 2) :=
    hidx₀.trans (congrArg ENNReal.ofReal dim_connection_mul_self)
  have htop : jonesIndex N R ≠ ⊤ := by
    rw [hidx]
    exact ENNReal.ofReal_ne_top
  have h5 : 5 < jonesIndex N R := by
    rw [hidx, show (5 : ℝ≥0∞) = ENNReal.ofReal 5 by simp,
      ENNReal.ofReal_lt_ofReal_iff_of_nonneg (by norm_num)]
    have : (56 / 25 : ℝ) ≤ root ^ 2 - 1 := by nlinarith
    nlinarith
  have h21 : jonesIndex N R ≤ ENNReal.ofReal (21 / 4) := by
    rw [hidx]
    refine ENNReal.ofReal_le_ofReal ?_
    have h1 : root ^ 2 - 1 ≤ 2247204 / 1000000 := by nlinarith
    have h0 : 0 ≤ root ^ 2 - 1 := by nlinarith
    nlinarith
  obtain ⟨V, Γ, hΓ⟩ := exists_isPrincipalGraph_of_jonesIndex_ne_top hN hR hNR htop
  -- the loops of the graph count the morphisms from the unit into the powers
  have key : ∀ k, 1 ≤ k → Γ.walkCount (2 * k) Γ.base =
      finrank ℂ (𝟙_ (ConnCat graph) ⟶ objPow algebraObj k) := by
    intro k hk
    obtain ⟨i⟩ := nonempty_map_objPow Φ em k
    rw [← finrank_unit_hom_pow_eq_walkCount hN hR hNR htop hΓ.2.2.2.2 hk]
    exact ((Linear.homCongr ℂ (Functor.Monoidal.εIso Φ) i.symm).trans
      (LinearEquiv.ofBijective (Functor.mapLinearMap ℂ Φ
        (X := 𝟙_ (ConnCat graph)) (Y := objPow algebraObj k))
        ⟨Φ.map_injective, Φ.map_surjective⟩).symm).finrank_eq
  have hthree : ∀ (𝔄 : Type) [Ring 𝔄] [StarRing 𝔄] [Algebra ℂ 𝔄] [StarModule ℂ 𝔄]
      (G : CommutingSquareLattice 𝔄), IsStandardInvariant N R G →
      finrank ℂ (G.alg 0 2) = 3 := fun 𝔄 _ _ _ _ G hG => by
    rw [finrank_alg_eq_walkCount hG hΓ 2, key 2 (by norm_num)]
    exact finrank_unit_hom_sq_algebraObj
  obtain ⟨𝔄, _, _, _, _, G, hG⟩ := exists_standardInvariant hN hR hNR htop
  have hirr : IsIrreducible N R := by
    refine (isIrreducible_iff hG).2 ?_
    have := G.alg_finite 0 1
    have h1 : finrank ℂ (G.alg 0 1).toSubalgebra = 1 := by
      refine (finrank_alg_eq_walkCount hG hΓ 1).trans ((key 1 le_rfl).trans ?_)
      exact ((Linear.homCongr ℂ (Iso.refl _) (λ_ algebraObj)).finrank_eq).trans
        finrank_unit_hom_algebraObj
    exact StarSubalgebra.toSubalgebra_injective (Subalgebra.eq_bot_of_finrank_one h1)
  refine ⟨H, _, _, _, N, R, hN, hR, hirr, hidx, h5, h21, fun hT => ?_, hthree⟩
  have hA := (isTemperleyLiebJones_iff_isPrincipalGraph hN hR hNR htop
    (le_trans (by norm_num) h5.le)).1 hT
  have h2 := (finrank_alg_eq_walkCount hG hA 2).trans (walkCount_dynkinAInfty_two_mul 2)
  rw [hthree 𝔄 G hG, catalan_two] at h2
  omega

end SmallIndexSubfactors
