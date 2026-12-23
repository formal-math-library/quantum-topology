import Canon.Subfactor.ADE.Proofs.BimodPowerHom
import Canon.Lemmas.Subfactor.ADE.FlatCount
import Canon.Lemmas.Subfactor.Connection.Model
import Canon.Lemmas.Subfactor.SectorModel.Subfactor

/-!
# The subfactor of the connection of a scalar

The connection of a scalar of a connected graph with a vertex of degree one gives a subfactor of
a hyperfinite factor of type II₁ of index `β²`, in which the maps from `N` into the powers of `M`
are the flat fields into the powers of the connection
(`Subfactor.StringGraph.EpsilonData.exists_subfactor_walkCount`): their dimensions are the
numbers of closed walks at the base of its principal graph.
-/

open CategoryTheory MonoidalCategory

namespace Subfactor

universe u

/-- A full faithful monoidal functor keeps the dimensions of the maps from the unit into the
powers. -/
theorem finrank_unit_hom_objPow_map {C D : Type*} [Category C] [Category D] [MonoidalCategory C]
    [MonoidalCategory D] [Preadditive C] [Preadditive D] [Linear ℂ C] [Linear ℂ D]
    (Φ : C ⥤ D) [Φ.Monoidal] [Φ.Additive] [Φ.Linear ℂ] [Φ.Full] [Φ.Faithful] {a : C} {b : D}
    (e : Φ.obj a ≅ b) (k : ℕ) :
    Module.finrank ℂ (𝟙_ D ⟶ objPow b k) = Module.finrank ℂ (𝟙_ C ⟶ objPow a k) := by
  have hiso : ∀ k, Nonempty (Φ.obj (objPow a k) ≅ objPow b k) := by
    intro k
    induction k with
    | zero => exact ⟨(Functor.Monoidal.εIso Φ).symm⟩
    | succ k ih =>
      obtain ⟨f⟩ := ih
      exact ⟨(Functor.Monoidal.μIso Φ _ _).symm ≪≫ (f ⊗ᵢ e)⟩
  obtain ⟨f⟩ := hiso k
  refine ((LinearEquiv.ofBijective (Functor.mapLinearMap ℂ Φ (X := 𝟙_ C) (Y := objPow a k))
    ⟨Φ.map_injective, Φ.map_surjective⟩).trans
    (Linear.homCongr ℂ (Functor.Monoidal.εIso Φ).symm f)).finrank_eq.symm

namespace StringGraph.EpsilonData

variable {K : StringGraph} (d : EpsilonData K)

/-- The product of the connection with its conjugate, as an object of the category of
connections. -/
noncomputable abbrev gen : ConnCat K :=
  d.conn.comp d.conn.dual

/-- The power, as an object of the category of connections. -/
noncomputable abbrev powerObj (k : ℕ) : ConnCat K :=
  d.power k

/-- The connection of the power, as an object of the category of connections. -/
theorem objPow_eq_power : ∀ k : ℕ, objPow d.gen k = d.powerObj k
  | 0 => rfl
  | k + 1 => by
    show (objPow d.gen k ⊗ d.gen) = _
    rw [objPow_eq_power k]
    rfl

/-- The maps into a power in the category of connections are the flat fields. -/
theorem finrank_unit_hom_power (hK : K.IsConnected) (k : ℕ) :
    Module.finrank ℂ (𝟙_ (ConnCat K) ⟶ objPow d.gen k) =
      Module.finrank ℂ (Connection.Flat (Connection.one K) (d.power k)) := by
  rw [d.objPow_eq_power k]
  exact (LinearEquiv.trans (Connection.flatEquivHom hK (Connection.one K) (d.power k))
    (LinearEquiv.ofBijective (Functor.mapLinearMap ℂ (ConnCat.toSect K)
        (X := 𝟙_ (ConnCat K)) (Y := d.powerObj k))
      ⟨(ConnCat.toSect K).map_injective, (ConnCat.toSect K).map_surjective⟩).symm).finrank_eq.symm

/-- **The subfactor of the connection of a scalar.** -/
theorem exists_subfactor_walkCount [Nonempty {v // K.start v}] (hK : K.IsConnected) (hβ : 1 < K.β)
    {o : K.V} (ho : (K.adjMatrix ^ 2) o o ≤ 1) :
    ∃ (H : Type u) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℂ H) (_ : CompleteSpace H)
      (N M : VonNeumannAlgebra H),
      N ≤ M ∧ N.IsIIOneFactor ∧ M.IsIIOneFactor ∧ M.IsHyperfiniteB ∧
        VonNeumannAlgebra.jonesIndex N M = ENNReal.ofReal (K.β * K.β) ∧
        ∀ (V : Type) (Γ : PointedGraph V),
          IsPrincipalGraph (Subalgebra.comap M.toSubalgebra.val N.toSubalgebra) Γ → ∀ k, 1 ≤ k →
            Γ.walkCount (2 * k) Γ.base =
              Module.finrank ℂ (Connection.Flat (Connection.one K) (d.power k)) := by
  obtain ⟨S⟩ := d.conn.nonempty_sectorModel hK hβ
  have hfin : ∀ c c' : ConnCat K, Module.Finite ℂ (c ⟶ c') := fun c c' =>
    Connection.finite_hom hK c c'
  have ha : Module.finrank ℂ (𝟙_ (ConnCat K) ⟶ d.gen) ≤ 1 := by
    refine (Connection.finrank_hom_le_sum_count hK _ _ o).trans ?_
    rw [Finset.sum_eq_single o]
    · have h2 := d.count_power 1 o o
      rw [show d.power 1 = (Connection.one K).comp (d.conn.comp d.conn.dual) from rfl,
        Connection.count_comp, Finset.sum_eq_single o] at h2
      · rw [show Connection.count (K := K) (L := K) (𝟙_ (ConnCat K)) o o = 1 from
          (Connection.count_ofAut (Equiv.refl K.V) (fun _ _ => Iff.rfl) (fun _ => Iff.rfl)
            (fun _ => rfl) o o).trans (if_pos rfl), mul_one]
        rw [show (Connection.one K).count o o = 1 from
          (Connection.count_ofAut _ _ _ _ o o).trans (if_pos rfl), one_mul] at h2
        rw [h2]
        exact ho
      · intro b _ hb
        rw [show (Connection.one K).count o b = 0 from
          (Connection.count_ofAut _ _ _ _ o b).trans (if_neg (Ne.symm hb)), zero_mul]
      · simp
    · intro b _ hb
      rw [show Connection.count (K := K) (L := K) (𝟙_ (ConnCat K)) o b = 0 from
        (Connection.count_ofAut (Equiv.refl K.V) (fun _ _ => Iff.rfl) (fun _ => Iff.rfl)
          (fun _ => rfl) o b).trans (if_neg (Ne.symm hb)), mul_zero]
    · simp
  let _ : MonObj d.gen := d.conn.monObj
  obtain ⟨H, _, _, _, N, M, hNM, hN, hM, hyp, hidx, Φ, _, _, _, _, _, ⟨e⟩⟩ :=
    SectorModel.exists_subfactor.{u} S hfin ha
  refine ⟨H, _, _, _, N, M, hNM, hN, hM, hyp, hidx, fun V Γ hΓ k hk => ?_⟩
  rw [← finrank_unit_hom_pow_eq_walkCount hN hM hNM (by rw [hidx]; exact ENNReal.ofReal_ne_top) hΓ
    hk, finrank_unit_hom_objPow_map Φ e k, d.finrank_unit_hom_power hK k]

end StringGraph.EpsilonData

end Subfactor
