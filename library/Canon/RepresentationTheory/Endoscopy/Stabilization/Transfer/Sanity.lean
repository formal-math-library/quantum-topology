import Canon.RepresentationTheory.Endoscopy.Stabilization.Transfer
import Canon.RepresentationTheory.Endoscopy.Basic.Sanity
import Canon.RepresentationTheory.Endoscopy.Transfer.Sanity
import Canon.AlgebraicGeometry.Group.Reductive.SimplyConnectedCover.Sanity
import Canon.AlgebraicGeometry.Group.Linear.Torus.Sanity

universe u v

noncomputable section

namespace Endoscopy.StabilizationTransferSanity

open CategoryTheory Endoscopy Endoscopy.TransferSanity AlgebraicGeometry.AffineGroupScheme

/-- The elements of `ℤ/2`. -/
theorem zmod2_cases (x : ZMod 2) : x = 0 ∨ x = 1 := by revert x; decide

/-- The sign character `a ↦ (-1)^a` of `ℤ/2`. -/
def signChar : AddChar (ZMod 2) ℂ where
  toFun a := if a = 0 then 1 else -1
  map_zero_eq_one' := if_pos rfl
  map_add_eq_mul' a b := by
    have h11 : (1 : ZMod 2) + 1 = 0 := by decide
    have h10 : (1 : ZMod 2) ≠ 0 := by decide
    rcases zmod2_cases a with rfl | rfl <;> rcases zmod2_cases b with rfl | rfl <;>
      simp only [add_zero, zero_add, h11, h10, ↓reduceIte, mul_neg, mul_one, neg_neg]

theorem signChar_zero : signChar 0 = 1 :=
  show (if (0 : ZMod 2) = 0 then (1 : ℂ) else -1) = 1 from if_pos rfl

theorem signChar_one : signChar 1 = -1 :=
  show (if (1 : ZMod 2) = 0 then (1 : ℂ) else -1) = -1 from if_neg (by decide)

/-- `ℤ/3`, written multiplicatively. -/
abbrev G3 : Type := Multiplicative (ZMod 3)

/-- Inversion `G3_a → G3_b` between centralisers (all of `G3`, which is commutative). -/
def invCent (a b : G3) : Subgroup.centralizer {a} ≃* Subgroup.centralizer {b} where
  toFun x := ⟨(x : G3)⁻¹, Subgroup.mem_centralizer_singleton_iff.mpr (mul_comm _ _)⟩
  invFun x := ⟨(x : G3)⁻¹, Subgroup.mem_centralizer_singleton_iff.mpr (mul_comm _ _)⟩
  left_inv _ := Subtype.ext (inv_inv _)
  right_inv _ := Subtype.ext (inv_inv _)
  map_mul' x y := Subtype.ext (mul_inv (x : G3) y)

/-- The admissible isomorphisms of the `ℤ/3` example: those acting by inversion. -/
def admInv (T' T : Subgroup G3) : Set (T' ≃* T) := {φ | ∀ x, (φ x : G3) = (x : G3)⁻¹}

/-- The diagonal torus `T̂ ⊆ GL₂(ℂ)` is commutative. -/
instance instCommGroupTorusHat : CommGroup torusHat :=
  { (inferInstance : Group torusHat) with mul_comm := torusHat_mul_comm }

/-- The diagonal torus `T̂ ⊆ GL₂(ℂ)` is connected, being the image of `ℂˣ × ℂˣ`. -/
instance instConnectedSpaceTorusHat : ConnectedSpace torusHat :=
  isConnected_iff_connectedSpace.mp ⟨⟨1, Subgroup.one_mem _⟩, isPreconnected_torusHat⟩

/-- A continuous homomorphism from a connected commutative group `T̂` lands in
`Cent(ι κ, Ĝ)°`. -/
theorem iota_mem_endoscopicDual {Ghat That : Type v} [Group Ghat] [TopologicalSpace Ghat]
    [IsTopologicalGroup Ghat] [CommGroup That] [TopologicalSpace That] [ConnectedSpace That]
    {ι : That →* Ghat} (hι : Continuous ι) (κ t : That) : ι t ∈ endoscopicDual (ι κ) := by
  let f : That → Subgroup.centralizer {ι κ} := fun x =>
    ⟨ι x, Subgroup.mem_centralizer_singleton_iff.mpr (by rw [← map_mul, ← map_mul, mul_comm])⟩
  have hsub : Set.range f ⊆ connectedComponent (1 : Subgroup.centralizer {ι κ}) :=
    (isPreconnected_range (hι.subtype_mk _)).subset_connectedComponent
      ⟨1, Subtype.ext (map_one ι)⟩
  exact ⟨f t, hsub ⟨t, rfl⟩, rfl⟩

/-- A continuous automorphism of `Ĝ` fixing `s` preserves `Cent(s, Ĝ)°`. -/
theorem mulAut_mem_endoscopicDual {Ghat : Type v} [Group Ghat] [TopologicalSpace Ghat]
    [IsTopologicalGroup Ghat] (φ : MulAut Ghat) (hφ : Continuous φ) (s : Ghat) (hs : φ s = s)
    {g : Ghat} (hg : g ∈ endoscopicDual s) : φ g ∈ endoscopicDual s := by
  obtain ⟨c, hc, rfl⟩ := hg
  have hmem : ∀ x : Subgroup.centralizer {s}, φ x ∈ Subgroup.centralizer {s} := fun x =>
    Subgroup.mem_centralizer_singleton_iff.mpr (by
      have h := congrArg φ (Subgroup.mem_centralizer_singleton_iff.mp x.2)
      rwa [map_mul, map_mul, hs] at h)
  let ψ : Subgroup.centralizer {s} → Subgroup.centralizer {s} := fun x => ⟨φ x, hmem x⟩
  have hψ : Continuous ψ := (hφ.comp continuous_subtype_val).subtype_mk _
  have h1 : ψ 1 = 1 := Subtype.ext (map_one φ)
  have h := hψ.image_connectedComponent_subset (1 : Subgroup.centralizer {s})
  rw [h1] at h
  exact ⟨ψ c, h ⟨c, hc, rfl⟩, rfl⟩

/-- The projection `p : 𝔾_m² → 𝔾_m`, `(a, b) ↦ a`. -/
def projFst (K : Type u) [Field K] : splitTorus K 2 ⟶ splitTorus K 1 where
  app _ := GrpCat.ofHom
    { toFun := fun t _ => t 0, map_one' := rfl, map_mul' := fun _ _ => rfl }
  naturality _ _ _ := rfl

/-- The retraction `𝔾_m² → 𝔾_m`, `(a, b) ↦ b`, of the inclusion of `1 × 𝔾_m`. -/
def projSnd (K : Type u) [Field K] : splitTorus K 2 ⟶ splitTorus K 1 where
  app _ := GrpCat.ofHom
    { toFun := fun t _ => t 1, map_one' := rfl, map_mul' := fun _ _ => rfl }
  naturality _ _ _ := rfl

/-- `b ↦ (1, b)` on points. -/
def inclSndHom (M : Type u) [Monoid M] : (Fin 1 → M) →* (Fin 2 → M) :=
  (MonoidHom.mulSingle (fun _ : Fin 2 => M) 1).comp (Pi.evalMonoidHom (fun _ : Fin 1 => M) 0)

theorem inclSndHom_zero {M : Type u} [Monoid M] (t : Fin 1 → M) : inclSndHom M t 0 = 1 :=
  Pi.mulSingle_eq_of_ne (M := fun _ : Fin 2 => M) (i := 0) (i' := 1) (by decide) (t 0)

theorem inclSndHom_one {M : Type u} [Monoid M] (t : Fin 1 → M) : inclSndHom M t 1 = t 0 :=
  Pi.mulSingle_eq_same (M := fun _ : Fin 2 => M) 1 _

theorem inclSndHom_comp {M N : Type u} [Monoid M] [Monoid N] (f : M →* N) (t : Fin 1 → M) :
    inclSndHom N (f ∘ t) = f ∘ inclSndHom M t :=
  funext <| Fin.forall_fin_two.mpr
    ⟨by simp only [Function.comp_apply, inclSndHom_zero, map_one],
      by simp only [Function.comp_apply, inclSndHom_one]⟩

/-- The inclusion `𝔾_m → 𝔾_m²`, `b ↦ (1, b)`, of the kernel `C̃' = 1 × 𝔾_m`. -/
def inclSnd (K : Type u) [Field K] : splitTorus K 1 ⟶ splitTorus K 2 where
  app R := GrpCat.ofHom (inclSndHom (R : Type u)ˣ)
  naturality R S φ := by
    ext t
    exact inclSndHom_comp (Units.map (φ.hom : R →* S)) t

theorem inclSnd_app_zero (K : Type u) [Field K] (R : CommAlgCat.{u} K)
    (t : (splitTorus K 1).obj R) : ((inclSnd K).app R).hom t 0 = 1 :=
  inclSndHom_zero (M := (R : Type u)ˣ) t

theorem inclSnd_app_one (K : Type u) [Field K] (R : CommAlgCat.{u} K)
    (t : (splitTorus K 1).obj R) : ((inclSnd K).app R).hom t 1 = t 0 :=
  inclSndHom_one (M := (R : Type u)ˣ) t

theorem inclSnd_comp_projSnd (K : Type u) [Field K] : inclSnd K ≫ projSnd K = 𝟙 _ := by
  ext R t
  funext i
  fin_cases i
  exact inclSnd_app_one K R t

/-- `1 × 𝔾_m ⊆ 𝔾_m²` as a closed subgroup (it has the retraction `(a, b) ↦ b`). -/
def kernelTorus (K : Type u) [Field K] : ClosedSubgroup (splitTorus K 2) where
  group := splitTorus K 1
  ι := inclSnd K
  isClosedEmbedding :=
    ReductiveExample.isClosedEmbedding_of_comp_eq_id _ _ (inclSnd_comp_projSnd K)

/-- The unit `1 ⊆ G` as a closed subgroup. -/
def unitClosedSubgroup (K : Type u) [Field K] (G : CommAlgCat.{u} K ⥤ GrpCat.{u})
    [(G ⋙ forget GrpCat).IsCorepresentable] : ClosedSubgroup G where
  group := Example.trivialGroup K
  ι := Example.unitHom K G
  isClosedEmbedding := Example.isClosedEmbedding_unitHom K G

/-- `ker p = 1 × 𝔾_m` on `R`-points. -/
theorem ker_projFst (K : Type u) [Field K] (R : CommAlgCat.{u} K) :
    ((projFst K).app R).hom.ker = ((kernelTorus K).ι.app R).hom.range := by
  ext t
  rw [MonoidHom.mem_ker, MonoidHom.mem_range]
  constructor
  · intro h
    have h0 : t 0 = 1 := congrFun h 0
    refine ⟨fun _ => t 1, funext fun i => ?_⟩
    fin_cases i
    · exact (inclSnd_app_zero K R _).trans h0.symm
    · exact inclSnd_app_one K R _
  · rintro ⟨s, rfl⟩
    funext i
    exact inclSnd_app_zero K R s

/-- The commutator subgroup of the commutative group `𝔾_m^n(R)` is trivial. -/
theorem commutator_splitTorus (K : Type u) [Field K] (n : ℕ) (R : CommAlgCat.{u} K) :
    commutator ((splitTorus K n).obj R) = ⊥ := by
  rw [commutator_def, Subgroup.commutator_eq_bot_iff_le_centralizer]
  intro x _ y _
  exact funext fun _ => mul_comm _ _

/-- `1 → 𝔾_m^n` is the derived subgroup: `[𝔾_m^n(K̄), 𝔾_m^n(K̄)] = 1`. -/
theorem isDerivedSubgroup_unitHom_splitTorus (K : Type u) [Field K] (n : ℕ) :
    IsDerivedSubgroup (Example.unitHom K (splitTorus K n)) :=
  ⟨Example.isClosedEmbedding_unitHom K _, Example.isSmooth_trivialGroup K, by
    rw [commutator_splitTorus]
    exact MonoidHom.range_one⟩

/-- Two adelic classes with invariants `0, 1 ∈ coker¹ = ℤ/2`, `f_G = (3, 1)`, `κ` the sign
character: `f_G^κ(δ) = 3 · 1 + 1 · (-1) = 2`. -/
theorem adelicKappaOrbitalIntegral_sign :
    adelicKappaOrbitalIntegral (![0, 1] : Fin 2 → ZMod 2) signChar ![3, 1] = 2 := by
  simp only [adelicKappaOrbitalIntegral, tsum_fintype, Fin.sum_univ_two, Matrix.cons_val_zero,
    Matrix.cons_val_one, signChar_zero, signChar_one]
  norm_num

/-- Degenerate: for `κ = 1` the κ-orbital integral is the plain sum over the stable class. -/
theorem adelicKappaOrbitalIntegral_one {C A : Type*} [AddCommGroup A] (inv : C → A) (fG : C → ℂ) :
    adelicKappaOrbitalIntegral inv 1 fG = ∑' γ, fG γ := by
  simp only [adelicKappaOrbitalIntegral, AddChar.one_apply, mul_one]

/-- Fourier inversion on `coker¹ = ℤ/2`: `Σ_κ f_G^κ(δ) = |ℤ/2| · f_G(δ)`, only the class with
trivial invariant surviving. -/
theorem adelicKappaOrbitalIntegral_fourier :
    adelicKappaOrbitalIntegral (![0, 1] : Fin 2 → ZMod 2) 1 ![3, 1] +
      adelicKappaOrbitalIntegral (![0, 1] : Fin 2 → ZMod 2) signChar ![3, 1] = 2 * 3 := by
  simp only [adelicKappaOrbitalIntegral, tsum_fintype, Fin.sum_univ_two, Matrix.cons_val_zero,
    Matrix.cons_val_one, signChar_zero, signChar_one, AddChar.one_apply]
  norm_num

/-- `𝒢'` commutes with `s' = ι(κ)`: `ᴸT` does because `T̂` is commutative and `κ ∈ T̂^Γ`, and
`Ĝ' = Cent(s', Ĝ)°` does by definition. -/
theorem kappaLSubgroup_commute_s {W : Type*} [Group W] [TopologicalSpace W]
    {Ghat That : Type v} [Group Ghat] [TopologicalSpace Ghat] [IsTopologicalGroup Ghat]
    [CommGroup That] [TopologicalSpace That] [ConnectedSpace That] {ρT : W →* MulAut That}
    {ρG : W →* MulAut Ghat} {ι : That →* Ghat} (ξT : LMorphism ρT ρG ι) (κ : That)
    (hκ : ∀ w, ρT w κ = κ) :
    ∀ x ∈ kappaLSubgroup ξT κ hκ,
      x * SemidirectProduct.inl (ι κ) = SemidirectProduct.inl (ι κ) * x := by
  have hle : kappaLSubgroup ξT κ hκ ≤
      Subgroup.centralizer {SemidirectProduct.inl (ι κ)} := by
    refine sup_le ?_ ?_
    · rintro _ ⟨y, rfl⟩
      rw [Subgroup.mem_centralizer_singleton_iff, ← ξT.toHom_inl, ← map_mul, ← map_mul]
      congr 1
      ext
      · simp only [SemidirectProduct.mul_left, SemidirectProduct.left_inl, hκ,
          SemidirectProduct.right_inl, map_one, MulAut.one_apply]
        exact mul_comm _ _
      · simp only [SemidirectProduct.mul_right, SemidirectProduct.right_inl, mul_one, one_mul]
    · rintro _ ⟨g, ⟨c, -, rfl⟩, rfl⟩
      rw [Subgroup.mem_centralizer_singleton_iff, ← map_mul, ← map_mul]
      exact congrArg SemidirectProduct.inl (Subgroup.mem_centralizer_singleton_iff.mp c.2)
  exact fun x hx => Subgroup.mem_centralizer_singleton_iff.mp (hle hx)

/-- `κ = diag(1, -1)`, as a point of the diagonal torus `T̂`. -/
def kappaGL2 : torusHat := ⟨sDiag, Subgroup.mem_centralizer_singleton_iff.mpr rfl⟩

/-- `𝒢'` is a split extension of `W`: it maps onto `W` (through `ᴸT`). -/
theorem kappaLSubgroup_surjective {W : Type*} [Group W] [TopologicalSpace W]
    {Ghat That : Type v} [Group Ghat] [TopologicalSpace Ghat] [IsTopologicalGroup Ghat]
    [CommGroup That] [TopologicalSpace That] [ConnectedSpace That] {ρT : W →* MulAut That}
    {ρG : W →* MulAut Ghat} {ι : That →* Ghat} (ξT : LMorphism ρT ρG ι) (κ : That)
    (hκ : ∀ w, ρT w κ = κ) (w : W) :
    ∃ x ∈ kappaLSubgroup ξT κ hκ, x.right = w :=
  ⟨ξT.toHom (SemidirectProduct.inr w), Subgroup.mem_sup_left ⟨_, rfl⟩,
    by rw [ξT.right_toHom, SemidirectProduct.right_inr]⟩

/-- Characterisation 1, `𝒢' ∩ Ĝ = Ĝ'`: `inl g ∈ 𝒢'` iff `g ∈ Ĝ' = Cent(s', Ĝ)°`, for `W` acting on
`Ĝ` by continuous automorphisms (algebraic ones in the source). Uses that `T̂` is connected: for
the discrete `T̂ = Ĝ = ℤˣ`, `κ = -1`, `inl (-1) ∈ 𝒢'` but `Cent(-1, ℤˣ)° = 1`. -/
theorem kappaLSubgroup_inl_mem_iff {W : Type*} [Group W] [TopologicalSpace W]
    {Ghat That : Type v} [Group Ghat] [TopologicalSpace Ghat] [IsTopologicalGroup Ghat]
    [CommGroup That] [TopologicalSpace That] [ConnectedSpace That] {ρT : W →* MulAut That}
    {ρG : W →* MulAut Ghat} {ι : That →* Ghat} (ξT : LMorphism ρT ρG ι) (κ : That)
    (hκ : ∀ w, ρT w κ = κ) (hρ : ∀ w, Continuous (ρG w)) (g : Ghat) :
    SemidirectProduct.inl g ∈ kappaLSubgroup ξT κ hκ ↔ g ∈ endoscopicDual (ι κ) := by
  have hcomm : ∀ z, ξT.toHom z * SemidirectProduct.inl (ι κ) =
      SemidirectProduct.inl (ι κ) * ξT.toHom z := by
    intro z
    rw [← ξT.toHom_inl, ← map_mul, ← map_mul]
    congr 1
    ext
    · simp only [SemidirectProduct.mul_left, SemidirectProduct.left_inl, hκ,
        SemidirectProduct.right_inl, map_one, MulAut.one_apply]
      exact mul_comm _ _
    · simp only [SemidirectProduct.mul_right, SemidirectProduct.right_inl, mul_one, one_mul]
  have hconj : ∀ y ∈ ξT.toHom.range, ∀ h ∈ (endoscopicDual (ι κ)).map SemidirectProduct.inl,
      y * h * y⁻¹ ∈ (endoscopicDual (ι κ)).map SemidirectProduct.inl := by
    rintro _ ⟨z, rfl⟩ _ ⟨n, hn, rfl⟩
    set y := ξT.toHom z
    let φ : MulAut Ghat := (ρG y.right).trans (MulAut.conj y.left)
    have hφ : Continuous φ := (continuous_const.mul (hρ y.right)).mul continuous_const
    have hyl : y = SemidirectProduct.inl y.left * SemidirectProduct.inr y.right :=
      (SemidirectProduct.inl_left_mul_inr_right y).symm
    have hconjφ : ∀ m : Ghat,
        y * SemidirectProduct.inl m * y⁻¹ = SemidirectProduct.inl (φ m) := by
      intro m
      have hg : ∀ a b c : Ghat ⋊[ρG] W, a * b * c * (a * b)⁻¹ = a * (b * c * b⁻¹) * a⁻¹ := by
        intros; group
      rw [hyl, hg, ← map_inv SemidirectProduct.inr, ← SemidirectProduct.inl_aut,
        ← map_inv SemidirectProduct.inl, ← map_mul, ← map_mul]
      rfl
    have hs : φ (ι κ) = ι κ := by
      have h := hconjφ (ι κ)
      rw [hcomm z, mul_inv_cancel_right] at h
      exact (SemidirectProduct.inl_injective h).symm
    exact ⟨φ n, mulAut_mem_endoscopicDual φ hφ _ hs hn, (hconjφ n).symm⟩
  have hle : ξT.toHom.range ≤ Subgroup.normalizer
      (((endoscopicDual (ι κ)).map SemidirectProduct.inl : Subgroup (Ghat ⋊[ρG] W)) :
        Set (Ghat ⋊[ρG] W)) := by
    intro y hy
    rw [Subgroup.mem_normalizer_iff]
    intro h
    refine ⟨hconj y hy h, fun hh => ?_⟩
    have := hconj y⁻¹ (inv_mem hy) _ hh
    simpa only [inv_inv, mul_assoc, inv_mul_cancel, mul_one, inv_mul_cancel_left] using this
  constructor
  · intro hg
    have hg' : SemidirectProduct.inl g ∈ (↑(ξT.toHom.range ⊔
        (endoscopicDual (ι κ)).map SemidirectProduct.inl) : Set (Ghat ⋊[ρG] W)) := hg
    rw [Subgroup.coe_mul_of_left_le_normalizer_right _ _ hle] at hg'
    obtain ⟨_, ⟨z, rfl⟩, _, ⟨n, hn, rfl⟩, h⟩ := hg'
    have hr : z.right = 1 := by
      have := congrArg SemidirectProduct.right h
      simpa only [SemidirectProduct.mul_right, ξT.right_toHom, SemidirectProduct.right_inl,
        mul_one] using this
    have hz : z = SemidirectProduct.inl z.left := by
      rw [← SemidirectProduct.inl_left_mul_inr_right z, hr]
      simp only [map_one, mul_one, SemidirectProduct.left_inl]
    rw [hz, ξT.toHom_inl] at h
    have h' : (SemidirectProduct.inl (ι z.left * n) : Ghat ⋊[ρG] W) = .inl g := by
      rw [map_mul]; exact h
    rw [← SemidirectProduct.inl_injective h']
    exact mul_mem (iota_mem_endoscopicDual (Sanity.LMorphism.continuous_eta ξT) κ _) hn
  · intro hg
    exact Subgroup.mem_sup_right (Subgroup.mem_map_of_mem _ hg)

/-- For `G = GL₂` split, `T` the diagonal torus and `κ = diag(1, -1)`, `𝒢'` commutes with
`s' = diag(1, -1)`, so the Weyl element `w = [[0, 1], [1, 0]]` is not in it (`Ĝ' = T̂`, not `Ĝ`). -/
theorem kappaLSubgroup_torusGL2 :
    (∀ x ∈ kappaLSubgroup (torusξ Unit) kappaGL2 (fun _ => rfl),
      x * SemidirectProduct.inl sDiag = SemidirectProduct.inl sDiag * x) ∧
      SemidirectProduct.inl weylElt ∉
        kappaLSubgroup (torusξ Unit) kappaGL2 (fun _ => rfl) := by
  have hle : kappaLSubgroup (torusξ Unit) kappaGL2 (fun _ => rfl) ≤
      Subgroup.centralizer {SemidirectProduct.inl sDiag} := by
    refine sup_le ?_ ?_
    · rintro _ ⟨y, rfl⟩
      have hx : (y.left : GL2hat) * sDiag = sDiag * y.left :=
        Subgroup.mem_centralizer_singleton_iff.mp y.left.2
      rw [Subgroup.mem_centralizer_singleton_iff]
      ext
      simp only [torusξ, SemidirectProduct.mul_left, SemidirectProduct.map_left,
        Subgroup.subtype_apply, SemidirectProduct.map_right, MonoidHom.id_apply,
        MonoidHom.one_apply, SemidirectProduct.left_inl, MulAut.one_apply, hx, Subgroup.coe_mul,
        Units.val_mul, SemidirectProduct.right_inl, PUnit.one_eq]
    · rintro _ ⟨g, ⟨c, -, rfl⟩, rfl⟩
      rw [Subgroup.mem_centralizer_singleton_iff, ← map_mul, ← map_mul]
      exact congrArg SemidirectProduct.inl (Subgroup.mem_centralizer_singleton_iff.mp c.2)
  refine ⟨fun x hx => Subgroup.mem_centralizer_singleton_iff.mp (hle hx), fun hw => ?_⟩
  have h := Subgroup.mem_centralizer_singleton_iff.mp (hle hw)
  rw [← map_mul, ← map_mul] at h
  have h01 := congrArg (fun g : GL2hat =>
    ((g : Matrix.GeneralLinearGroup (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ) 0 1)
    (SemidirectProduct.inl_injective h)
  simp only [weylElt, sDiag, MulMemClass.mk_mul_mk, Fin.isValue, Units.val_mul, Matrix.mul_apply,
    Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_fin_one, Matrix.cons_val_zero,
    Matrix.cons_val_one, Fin.sum_univ_two, mul_zero, mul_neg, mul_one, zero_add, add_zero] at h01
  norm_num at h01

/-- In `ℤ/3` with inversion as the admissible isomorphism and `S = G3 \ {1}`, the point
`1 ∈ ℤ/3` (written `ofAdd 1`) is an image from `G`, of `δ = ofAdd 2`. -/
theorem isImageFrom_ofAdd_one :
    IsImageFrom admInv {g : G3 | g ≠ 1} (Multiplicative.ofAdd 1) :=
  ⟨Multiplicative.ofAdd 2, by decide, invCent _ _, fun _ => rfl, by decide⟩

/-- Non-instance: `1` is not an image from `G`: its image under any admissible isomorphism is `1`,
which is not strongly regular. -/
theorem not_isImageFrom_one : ¬ IsImageFrom admInv {g : G3 | g ≠ 1} 1 := by
  rintro ⟨δ, hδ, φ, hφ, h⟩
  rw [hφ, inv_one] at h
  exact hδ h.symm

/-- Non-instance: with no admissible isomorphisms, nothing is an image from `G`. -/
theorem not_isImageFrom_empty (δ' : G3) :
    ¬ IsImageFrom (fun _ _ => (∅ : Set _)) {g : G3 | g ≠ 1} δ' := by
  rintro ⟨_, _, _, h, _⟩
  exact h

section Local

variable {W : Type} [Group W] [TopologicalSpace W] {n : ℕ}
  {Ghat : Subgroup (Matrix.GeneralLinearGroup (Fin n) ℂ)} (ρG : W →* MulAut Ghat)

/-- For connected `Ĝ`, on which `W` acts through a finite quotient, the trivial datum
`(G, ᴸG, 1, id)` gives a local elliptic datum. -/
theorem nonempty_localEllipticEndoscopicData [ConnectedSpace Ghat]
    (hρ : IsOpen (ρG.ker : Set W)) [ρG.ker.FiniteIndex] :
    Nonempty (LocalEllipticEndoscopicData ρG) :=
  ⟨Quot.mk _ ⟨trivialDatum (fun _ : Unit => (⊤ : Subgroup W)) hρ,
    trivialDatum_isElliptic (fun _ : Unit => (⊤ : Subgroup W)) hρ⟩⟩

/-- Every local elliptic datum has its (27.9) cocycle `a` a coboundary `σ ↦ σ⁻¹(z) z⁻¹` on all of
`W_{F_v}`, `z ∈ Z(Ĝ)`: its class in `H¹(F_v, Z(Ĝ))` is trivial. -/
theorem localEllipticEndoscopicData_coboundary (x : LocalEllipticEndoscopicData ρG) :
    ∃ E : {E : LanglandsShelstadDatum ρG (fun _ : Unit => (⊤ : Subgroup W)) // E.IsElliptic},
      Quot.mk _ E = x ∧ ∃ a : W → Ghat, (∀ w, a w ∈ Subgroup.center Ghat) ∧
        (∀ y, E.1.ξ.toHom y * .inl E.1.s = .inl E.1.s * E.1.ξ.toHom y * .inl (a y.right)) ∧
        ∃ z ∈ Subgroup.center Ghat, ∀ w, a w = (ρG w).symm z * z⁻¹ := by
  obtain ⟨E, rfl⟩ := Quot.exists_rep x
  obtain ⟨a, ha, hξ, hloc⟩ := E.1.exists_cocycle
  obtain ⟨z, hz, h⟩ := hloc ()
  exact ⟨E, rfl, a, ha, hξ, z, hz, fun w => h w (Subgroup.mem_top w)⟩

end Local

/-- `E = ℤ/4 \ {2} ⊆ H¹(F, T) = ℤ/4`, one place with `loc x = 2x`, `K(T/F)` of order `4`:
`ker = {0}` in `E`, so `ι(T, G) = 1/4`, which is `Nat.card ker / Nat.card K`. -/
theorem iotaCoefficient_example :
    iotaCoefficient {x : ZMod 4 | x ≠ 2} (fun (_ : Unit) x => 2 * x) (fun _ => 0)
        (⊤ : Subgroup (Multiplicative (ZMod 4))) =
      (Nat.card {x : ({x : ZMod 4 | x ≠ 2} : Set (ZMod 4)) // ∀ _ : Unit, 2 * (x : ZMod 4) = 0} :
        ℚ) / Nat.card (⊤ : Subgroup (Multiplicative (ZMod 4))) ∧
    iotaCoefficient {x : ZMod 4 | x ≠ 2} (fun (_ : Unit) x => 2 * x) (fun _ => 0)
        (⊤ : Subgroup (Multiplicative (ZMod 4))) = 1 / 4 := by
  have h1 : Nat.card {x : ({x : ZMod 4 | x ≠ 2} : Set (ZMod 4)) //
      ∀ _ : Unit, 2 * (x : ZMod 4) = 0} = 1 := by
    rw [Nat.card_eq_fintype_card]; decide
  have h4 : Nat.card (⊤ : Subgroup (Multiplicative (ZMod 4))) = 4 := by
    rw [Subgroup.card_top, Nat.card_eq_fintype_card]; rfl
  refine ⟨rfl, ?_⟩
  rw [iotaCoefficient, h1, h4]
  norm_num

/-- Degenerate: `H¹(F, T)` a point and `K(T/F)` trivial (`G = T = 1`) give `ι(T, G) = 1`. -/
theorem iotaCoefficient_trivial {V : Type*} :
    iotaCoefficient (Set.univ : Set Unit) (fun (_ : V) (_ : Unit) => ()) (fun _ => ())
      (⊥ : Subgroup Unit) = 1 := by
  have h : Nat.card {x : (Set.univ : Set Unit) // ∀ _ : V, () = ()} = 1 :=
    Nat.card_eq_one_iff_unique.mpr ⟨⟨fun _ _ => Subtype.ext (Subtype.ext rfl)⟩,
      ⟨⟨⟨(), trivial⟩, fun _ => rfl⟩⟩⟩
  rw [iotaCoefficient, h, Subgroup.card_bot]
  norm_num

/-- `Δ(δ', γ₀) = 2`, `Δ(δ', γ₁) = -1`, `f_G = (5, 3)`: `f'(δ') = 2 · 5 - 3 = 7`. -/
theorem localTransfer_example :
    localTransfer (fun _ : Unit => Finsupp.single (0 : Fin 2) (2 : ℂ) + Finsupp.single 1 (-1))
      ![5, 3] () = 7 := by
  rw [localTransfer, Finsupp.sum_add_index' (fun _ => zero_mul _) (fun _ _ _ => add_mul _ _ _),
    Finsupp.sum_single_index (zero_mul _), Finsupp.sum_single_index (zero_mul _)]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
  norm_num

/-- If `Δ(c δ', γ) = η(c)⁻¹ Δ(δ', γ)`, then `f'_v` is `η⁻¹`-equivariant. -/
theorem localTransfer_equivariant {Δ' Γr Ct : Type*} [SMul Ct Δ'] (Δ : Δ' → Γr →₀ ℂ)
    (η : Ct → ℂ) (hΔ : ∀ c δ', Δ (c • δ') = (η c)⁻¹ • Δ δ') (fG : Γr → ℂ) (c : Ct) (δ' : Δ') :
    localTransfer Δ fG (c • δ') = (η c)⁻¹ * localTransfer Δ fG δ' := by
  simp only [localTransfer, hΔ, Finsupp.mul_sum]
  rw [Finsupp.sum_smul_index fun _ => zero_mul _]
  simp only [mul_assoc]

/-- Degenerate: `f'_v(δ') = 0` when `Δ(δ', ·) = 0` (`δ'` not a norm). -/
theorem localTransfer_zero {Δ' Γr : Type*} (Δ : Δ' → Γr →₀ ℂ) (fG : Γr → ℂ) (δ' : Δ')
    (h : Δ δ' = 0) : localTransfer Δ fG δ' = 0 := by
  rw [localTransfer, h, Finsupp.sum_zero_index]

/-- `η̃'_Z = (a, b) ↦ a²` on `Z̃' = ℂˣ × ℂˣ`, extending `η̃' = (a ↦ a²)` from `C̃' = ℂˣ × 1`. -/
theorem sq_fst_comp_inl :
    ((powMonoidHom 2 : ℂˣ →* ℂˣ).comp (MonoidHom.fst ℂˣ ℂˣ)).comp (MonoidHom.inl ℂˣ ℂˣ) =
      powMonoidHom 2 := by
  ext
  simp only [MonoidHom.coe_comp, MonoidHom.coe_fst, Function.comp_apply, MonoidHom.inl_apply,
    powMonoidHom_apply, Units.val_pow_eq_pow_val]

/-- `C̃' = ℂˣ × 1 ⊆ Z̃' = ℂˣ × ℂˣ → Z = ℂˣ` the second projection, `η̃'(a) = a²`,
`ζ = id`: `ζ̃'(2, 3) = 2² · 3 = 12`. -/
theorem zetaTilde_example :
    ((zetaTilde (MonoidHom.inl ℂˣ ℂˣ) (MonoidHom.snd ℂˣ ℂˣ) (powMonoidHom 2)
      ((powMonoidHom 2).comp (MonoidHom.fst ℂˣ ℂˣ)) sq_fst_comp_inl (MonoidHom.id ℂˣ)
        (Units.mk0 2 two_ne_zero, Units.mk0 3 three_ne_zero) : ℂˣ) : ℂ) = 12 := by
  simp only [zetaTilde, MonoidHom.mul_apply, MonoidHom.comp_apply, MonoidHom.coe_fst,
    MonoidHom.coe_snd, powMonoidHom_apply, MonoidHom.id_apply, Units.val_mul,
    Units.val_pow_eq_pow_val, Units.val_mk0]
  norm_num

/-- `ζ̃'` restricts to `η̃'` on `C̃'(𝔸)/C̃'(F)` when `C̃'` maps to `1` in `Z`. -/
theorem zetaTilde_comp_incl {Ct Zt Z : Type*} [Group Ct] [Group Zt] [Group Z] (incl : Ct →* Zt)
    (q : Zt →* Z) (η : Ct →* ℂˣ) (ηExt : Zt →* ℂˣ) (hη : ηExt.comp incl = η) (ζ : Z →* ℂˣ)
    (hq : q.comp incl = 1) : (zetaTilde incl q η ηExt hη ζ).comp incl = η := by
  ext c
  have h1 := DFunLike.congr_fun hq c
  have h2 := DFunLike.congr_fun hη c
  simp only [MonoidHom.comp_apply, MonoidHom.one_apply] at h1 h2
  simp only [zetaTilde, MonoidHom.coe_comp, Function.comp_apply, MonoidHom.mul_apply, h2, h1,
    map_one, mul_one]

end Endoscopy.StabilizationTransferSanity

