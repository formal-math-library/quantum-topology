import Canon.Lemmas.TopologicalTheories.Subfactor.SpokeModels.FourArms.Bounds
import Canon.Lemmas.Subfactor.HaagerupDual
import Canon.Lemmas.Subfactor.SmallIndex.DimensionBound
import Canon.Subfactor.SmallIndex.Proofs.IndexFiveQuarter.ConnectionDimensions
import Canon.Subfactor.SmallIndex.Proofs.TenOfParts

/-!
# The 4442 subfactor

The connection of the 4442 graphs gives an irreducible subfactor of index `3 + √5`. Its box space
`A 0 4` has dimension at most `14`, and the rotation of the three long arms gives `A 0 6` at least
`133` dimensions, more than in Temperley–Lieb–Jones.

## Main statements

* `FarTopology.Subfactor.exists_fourArms_of_field`
-/

open CategoryTheory MonoidalCategory Limits Module Subfactor SmallIndexSubfactors
open CategoryTheory.ObjectProperty.IsSchurClass (finrank_hom_congr)

universe u

namespace FarTopology.Subfactor

open FourArms

/-- The dimension of the connection squares to `3 + √5`. -/
theorem dim_fourArms_mul_self : conn.dim * conn.dim = 3 + √5 :=
  root_mul_root

/-- A translate that meets the square of the generator is even, and so is its square. -/
theorem isEvenBimodule_of_rotationBounds {M : Type u} [Ring M] [Algebra ℂ M]
    {N : Subalgebra ℂ M} {K' : ObjectProperty (BimodCatB ℂ ↥N)}
    (hK' : K'.IsFrobeniusClass ℂ (inclusionBimodule N)) {S S' : BimodCatB ℂ ↥N}
    (h : RotationBounds (inclusionBimodule N) S S') (hS : K' S) :
    IsEvenBimodule N S ∧ IsEvenBimodule N S' := by
  have hG := hK'.prop_gen
  have hGG := hK'.prop_tensor hG hG
  have hne := h.hom_SGG_GG
  rw [finrank_hom_congr (k := ℂ) (α_ S (inclusionBimodule N) (inclusionBimodule N)).symm
      (Iso.refl _),
    hK'.finrank_tensorRight (hK'.prop_tensor hS hG) hGG,
    hK'.finrank_tensorRight hS (hK'.prop_tensor hGG hG)] at hne
  obtain ⟨e⟩ := h.left_inv
  obtain ⟨e'⟩ := h.right_inv
  obtain ⟨e2⟩ := h.sq
  have hS1 : finrank ℂ (S ⟶ S) = 1 := by
    rw [finrank_hom_congr (k := ℂ) (ρ_ S).symm (ρ_ S).symm, finrank_tensorLeft_hom e e',
      hK'.finrank_end_unit]
  obtain ⟨Z, -, ⟨i⟩⟩ :=
    hK'.exists_iso_biprod hS (hK'.prop_tensor (hK'.prop_tensor hGG hG) hG) hS1 hne
  have hg := isEvenBimodule_inclusionBimodule N
  have hev : IsEvenBimodule N S := (((hg.tensor hg).tensor hg).tensor hg).of_retract
    ⟨biprod.inl ≫ i.inv, i.hom ≫ biprod.fst, by simp⟩
  exact ⟨hev, (hev.tensor hev).of_retract (Retract.ofIso e2.symm)⟩

/-- **The numbers of the 4442 connection**: the squares of the generator have at most `14` and its
cubes at least `133` endomorphisms. -/
theorem fourArms_dims
    (hfield : ∃ x, x ∈ Connection.Flat
      ((GraphTable.Automorphism.conn upper_check rotation_check).comp
        ((conn.comp conn.dual).comp (conn.comp conn.dual)))
      ((conn.comp conn.dual).comp (conn.comp conn.dual)) ∧ x ≠ 0)
    {M : Type u} [Ring M] [Algebra ℂ M] [Nontrivial M] {N : Subalgebra ℂ M} {E : M →ₗ[ℂ] M}
    (hEN : ∀ x, E x ∈ N) (hEl : ∀ a ∈ N, ∀ x, E (a * x) = a * E x)
    (hEr : ∀ a ∈ N, ∀ x, E (x * a) = E x * a) (n : ℕ) (b bs : Fin n → M)
    (hb : ∀ x, ∑ j, b j * E (bs j * x) = x) (hbs : ∀ x, ∑ j, E (x * b j) * bs j = x)
    (hNN : TensorPowerSucc.IsSchurSemisimple N N N) (hTN : TensorPowerSucc.IsSchurSemisimple N ⊤ N)
    (hc : ∀ z : ↥N, (∀ a : ↥N, a * z = z * a) → ∃ c : ℂ, z = c • (1 : ↥N))
    {K' : ObjectProperty (BimodCatB ℂ ↥N)} (hK' : K'.IsFrobeniusClass ℂ (inclusionBimodule N))
    (Φ : ConnCat graph ⥤ BimodCatB ℂ ↥N) [Φ.Monoidal] [Φ.Additive] [Φ.Linear ℂ] [Φ.Full]
    [Φ.Faithful] (hΦ : ∀ γ, K' (Φ.obj γ))
    (em : Φ.obj (connSquare conn) ≅ inclusionBimodule N)
    (h1 : finrank ℂ (𝟙_ (ConnCat graph) ⟶ connSquare conn) = 1) :
    finrank ℂ (𝟙_ (BimodCatB ℂ ↥N) ⟶ (fun Y : BimodCatB ℂ ↥N =>
        inclusionBimodule N ⊗ Y)^[4] (𝟙_ (BimodCatB ℂ ↥N))) ≤ 14 ∧
      133 ≤ finrank ℂ (𝟙_ (BimodCatB ℂ ↥N) ⟶ (fun Y : BimodCatB ℂ ↥N =>
        inclusionBimodule N ⊗ Y)^[6] (𝟙_ (BimodCatB ℂ ↥N))) := by
  have hB := rotationBounds Φ em h1 hfield
  obtain ⟨hS, hS'⟩ := isEvenBimodule_of_rotationBounds hK' hB (hΦ _)
  have hK := isFrobeniusClass_isEvenBimodule hEN hEl hEr b bs hb hbs hNN hc
  have hcube := hB.le_finrank_end_cube hK hS hS' (isInduction_inductionTop hTN)
  let G := inclusionBimodule N
  have hG := hK.prop_gen
  have p : ∀ {A : BimodCatB ℂ ↥N}, IsEvenBimodule N A → IsEvenBimodule N (G ⊗ A) :=
    fun hA => hK.prop_tensor hG hA
  have h0 := hK.prop_unit
  refine ⟨?_, ?_⟩
  · refine le_trans (le_of_eq ?_) hB.hom_GG_GG
    change finrank ℂ (𝟙_ _ ⟶ G ⊗ (G ⊗ (G ⊗ (G ⊗ 𝟙_ _)))) = _
    rw [← hK.finrank_tensorLeft h0 (p (p (p h0))), ← hK.finrank_tensorLeft (p h0) (p (p h0))]
    exact finrank_hom_congr (whiskerLeftIso G (ρ_ G)) (whiskerLeftIso G (ρ_ G))
  · refine hcube.trans (le_of_eq ?_)
    change _ = finrank ℂ (𝟙_ _ ⟶ G ⊗ (G ⊗ (G ⊗ (G ⊗ (G ⊗ (G ⊗ 𝟙_ _))))))
    rw [← hK.finrank_tensorLeft h0 (p (p (p (p (p h0))))),
      ← hK.finrank_tensorLeft (p h0) (p (p (p (p h0)))),
      ← hK.finrank_tensorLeft (p (p h0)) (p (p (p h0)))]
    exact (finrank_hom_congr (whiskerLeftIso G (whiskerLeftIso G (ρ_ G)))
      (whiskerLeftIso G (whiskerLeftIso G (ρ_ G)))).symm

/-- The 4442 subfactor, from the rotation field. -/
theorem exists_fourArms_of_field
    (hfield : ∃ x, x ∈ Connection.Flat
      ((GraphTable.Automorphism.conn upper_check rotation_check).comp
        ((conn.comp conn.dual).comp (conn.comp conn.dual)))
      ((conn.comp conn.dual).comp (conn.comp conn.dual)) ∧ x ≠ 0) :
    ∃ (H : Type u) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℂ H)
      (_ : CompleteSpace H) (N M : VonNeumannAlgebra H), N.IsIIOneFactor ∧ M.IsIIOneFactor ∧
        IsIrreducible N M ∧ VonNeumannAlgebra.jonesIndex N M = ENNReal.ofReal (3 + √5) ∧
        ¬ IsTemperleyLiebJones N M ∧
        ∀ (𝔄 : Type) [Ring 𝔄] [StarRing 𝔄] [Algebra ℂ 𝔄] [StarModule ℂ 𝔄]
          (G : CommutingSquareLattice 𝔄), IsStandardInvariant N M G →
          finrank ℂ (G.alg 0 4) ≤ 14 := by
  have : Nonempty {x // graph.start x} := ⟨⟨(0 : Fin 15), by decide +kernel⟩⟩
  have hle : ∑ x, Connection.count (K := graph) (L := graph) (conn.comp conn.dual) (0 : Fin 15) x *
      Connection.count (K := graph) (L := graph) (Connection.one graph) (0 : Fin 15) x ≤ 1 :=
    unit_count_le
  obtain ⟨H, _, _, _, N, M, hN, hM, hirr, hidx₀, hdims⟩ :=
    exists_subfactor_of_connection_dims.{u} conn isConnected_graph one_lt_root (0 : Fin 15) hle
      (fun f => f 3 ≤ 14 ∧ 133 ≤ f 5)
      fun hEN hEl hEr n b bs hb hbs hNN hTN hc _ hK' Φ _ _ _ _ _ hΦ em h1 =>
        fourArms_dims hfield hEN hEl hEr n b bs hb hbs hNN hTN hc hK' Φ hΦ em h1
  refine ⟨H, _, _, _, N, M, hN, hM, hirr,
    hidx₀.trans (congrArg ENNReal.ofReal dim_fourArms_mul_self), ?_,
    fun 𝔄 _ _ _ _ G hG => (hdims 𝔄 G hG).1⟩
  rintro ⟨𝔄, _, _, _, _, G, hG, hT⟩
  refine CommutingSquareLattice.not_isTemperleyLiebJones_of_catalan_lt (L := G) (k := 6) ?_ hT
  refine lt_of_lt_of_le ?_ (hdims 𝔄 G hG).2
  rw [catalan_eq_centralBinom_div]
  decide

end FarTopology.Subfactor
