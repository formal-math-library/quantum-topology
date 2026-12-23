import Canon.Other.Proofs.Lemmas.CharacterVariety.CharacterRigidity.Torus
import Canon.Other.Proofs.Lemmas.CharacterVariety.SurfaceRelator.SmallGroups
import Canon.Other.Proofs.Lemmas.Manifold.Surface.Type
import Canon.Other.Proofs.Lemmas.QuantumInvariant.AsymptoticFaithfulness.Components
import Canon.Other.Proofs.Lemmas.QuantumInvariant.AsymptoticFaithfulness.Connected
import Canon.Other.Proofs.Lemmas.QuantumInvariant.AsymptoticFaithfulness.Fixing
import Canon.Other.Proofs.Lemmas.QuantumInvariant.AsymptoticFaithfulness.OuterAction
import Canon.Other.Proofs.Lemmas.QuantumInvariant.LoopOperator.HandlebodyVanishing
import Canon.Other.Proofs.Lemmas.Skein.IntervalBundle.FreeAlgebra
import Canon.Other.Proofs.Lemmas.TQFT.StandardSurface.Classification
import Canon.Other.Proofs.Manifold.Surface.HyperellipticInvolution
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.GroupTheory.Subgroup.Center

/-!
# The mapping classes that fix every character, and the kernels of the quantum representations

Where a class acting by a conjugation on the fundamental group is trivial, the classes fixing
every character form a normal subgroup of order at most two, trivial from genus three on, so a
central one. When every central class fixes the characters this subgroup is the centre. A class
outside it moves the formal skein algebra, so by the local form it is seen at all large levels.

## Main results

* `Canon.QuantumRep.IsCharacterFixing.mem_center`
* `Canon.QuantumRep.exists_forall_notMem_ker`
* `Canon.QuantumRep.asymptoticFaithfulness_of_inner_eq_one`
-/

noncomputable section

open scoped Manifold ContDiff LaurentPolynomial

namespace Canon.QuantumRep

open CharacterVariety.CharacterRigidity

variable {S : ClosedOrientedManifold 2}

/-- A diffeomorphism as a continuous map. -/
abbrev markedMap (φ : markedDiffeomorphismGroup S.orientation (∅ : Set S.carrier)) :
    C(S.carrier, S.carrier) :=
  ⟨(φ : S.carrier ≃ₜ S.carrier), (φ : S.carrier ≃ₜ S.carrier).continuous⟩

/-- Diffeomorphisms of one mapping class are homotopic. -/
theorem homotopic_of_mk_eq {φ ψ : markedDiffeomorphismGroup S.orientation (∅ : Set S.carrier)}
    (h : MappingClassGroup.mk S.orientation ∅ φ = MappingClassGroup.mk S.orientation ∅ ψ) :
    (markedMap φ).Homotopic (markedMap ψ) := by
  obtain ⟨F, G, hF, -, -, -, -, h0, h1⟩ := MappingClassGroup.mk_eq_mk_iff.1 h
  refine ⟨{
    toFun := fun q => (φ : S.carrier ≃ₜ S.carrier) (F ((q.1 : ℝ), q.2))
    continuous_toFun := (φ : S.carrier ≃ₜ S.carrier).continuous.comp
      (hF.continuous.comp (by fun_prop))
    map_zero_left := fun x => by simp [h0]
    map_one_left := fun x => by simp [h1] }⟩

/-- A mapping class fixes the characters when all endomorphisms it induces on fundamental groups
keep the trace of every representation in `SL(2, ℂ)`. -/
def IsCharacterFixing (h : MappingClassGroup S.orientation (∅ : Set S.carrier)) : Prop :=
  ∀ φ, MappingClassGroup.mk S.orientation ∅ φ = h → ∀ (x : S.carrier)
    (θ : FundamentalGroup S.carrier x →* FundamentalGroup S.carrier x),
    IsLoopInducedBy (markedMap φ) θ → FixesCharacters θ

/-- A class acting by the identity at one point is trivial, for surfaces other than the sphere. -/
def InnerActsTrivially (S : ClosedOrientedManifold 2) : Prop :=
  ∀ g : ℕ, 1 ≤ g → IsSurfaceOfType g 0 S.carrier →
    ∀ (φ : markedDiffeomorphismGroup S.orientation (∅ : Set S.carrier)) (x : S.carrier)
      (p : Path ((φ : S.carrier ≃ₜ S.carrier) x) x),
      (∀ a, FundamentalGroup.fundamentalGroupMulEquivOfPath p
        (FundamentalGroup.map (markedMap φ) x a) = a) →
      MappingClassGroup.mk S.orientation ∅ φ = 1

variable [ConnectedSpace S.carrier]

instance pathConnectedSpace_carrier : PathConnectedSpace S.carrier :=
  have := ChartedSpace.locallyPathConnectedSpace (EuclideanSpace ℝ (Fin 2)) S.carrier
  pathConnectedSpace_iff_connectedSpace.2 inferInstance

/-- An endomorphism induced at a point exists. -/
theorem exists_isLoopInducedBy (φ : markedDiffeomorphismGroup S.orientation (∅ : Set S.carrier))
    (x : S.carrier) :
    ∃ θ : FundamentalGroup S.carrier x →* FundamentalGroup S.carrier x,
      IsLoopInducedBy (markedMap φ) θ :=
  ⟨_, isLoopInducedBy_of_path _ (PathConnectedSpace.somePath _ x)⟩

/-- The endomorphisms induced by a diffeomorphism are bijective. -/
theorem bijective_of_isLoopInducedBy
    {φ : markedDiffeomorphismGroup S.orientation (∅ : Set S.carrier)}
    {x : S.carrier} {θ : FundamentalGroup S.carrier x →* FundamentalGroup S.carrier x}
    (h : IsLoopInducedBy (markedMap φ) θ) : Function.Bijective θ := by
  refine h.bijective (g := markedMap φ⁻¹) ?_ ?_ <;>
    rw [show ContinuousMap.id S.carrier = markedMap (1 : markedDiffeomorphismGroup
      S.orientation (∅ : Set S.carrier)) from rfl]
  · exact homotopic_of_mk_eq (φ := φ⁻¹ * φ) (by simp)
  · exact homotopic_of_mk_eq (φ := φ * φ⁻¹) (by simp)

/-- One induced endomorphism fixing the characters suffices. -/
theorem isCharacterFixing_of_isLoopInducedBy
    {φ : markedDiffeomorphismGroup S.orientation (∅ : Set S.carrier)} {x : S.carrier}
    {θ : FundamentalGroup S.carrier x →* FundamentalGroup S.carrier x}
    (h : IsLoopInducedBy (markedMap φ) θ) (hθ : FixesCharacters θ) :
    IsCharacterFixing (MappingClassGroup.mk S.orientation ∅ φ) := by
  intro ψ hψ y θ' hθ'
  let q := PathConnectedSpace.somePath x y
  obtain ⟨v, hv⟩ :=
    ((h.of_homotopic (homotopic_of_mk_eq hψ)).moveBase q).exists_conj hθ'
  have e : θ' = (MulAut.conj v).toMonoidHom.comp
      (((FundamentalGroup.fundamentalGroupMulEquivOfPath q).toMonoidHom.comp θ).comp
        (FundamentalGroup.fundamentalGroupMulEquivOfPath q).symm.toMonoidHom) := MonoidHom.ext hv
  rw [e]
  exact (hθ.congr (FundamentalGroup.fundamentalGroupMulEquivOfPath q).symm).conj v

/-- Conjugates of classes fixing the characters fix them. -/
theorem IsCharacterFixing.conj {h : MappingClassGroup S.orientation (∅ : Set S.carrier)}
    (hh : IsCharacterFixing h) (c : MappingClassGroup S.orientation (∅ : Set S.carrier)) :
    IsCharacterFixing (c * h * c⁻¹) := by
  obtain ⟨φ, rfl⟩ := MappingClassGroup.mk_surjective _ _ h
  obtain ⟨γ, rfl⟩ := MappingClassGroup.mk_surjective _ _ c
  rw [← map_inv, ← map_mul, ← map_mul]
  obtain ⟨x⟩ : Nonempty S.carrier := ConnectedSpace.toNonempty
  obtain ⟨η, hη⟩ := exists_isLoopInducedBy γ x
  obtain ⟨η', hη'⟩ := exists_isLoopInducedBy γ⁻¹ x
  obtain ⟨θ, hθ⟩ := exists_isLoopInducedBy φ x
  obtain ⟨v, hv⟩ := (hη.comp hη').exists_conj
    (isLoopInducedBy_id.of_homotopic (f := (markedMap γ).comp (markedMap γ⁻¹)) (by
      rw [show ContinuousMap.id S.carrier = markedMap (1 : markedDiffeomorphismGroup
        S.orientation (∅ : Set S.carrier)) from rfl]
      exact homotopic_of_mk_eq (φ := γ * γ⁻¹) (by simp)))
  refine isCharacterFixing_of_isLoopInducedBy ((hη.comp hθ).comp hη') fun σ a => ?_
  have h1 := hh φ rfl x θ hθ (σ.comp η) (η' a)
  have h2 : a = v * η (η' a) * v⁻¹ := hv a
  simp only [MonoidHom.comp_apply] at h1 ⊢
  rw [h1]
  conv_rhs => rw [h2, map_mul, map_mul, map_inv]
  exact (CharacterVariety.HandlebodyDensity.sTr_conj _ _).symm

omit [ConnectedSpace S.carrier] in
/-- On a surface of positive genus an endomorphism fixing the characters is inner, or the genus is
at most two and any other one is inner or conjugate to it. -/
theorem exists_conj_or_exceptional {g : ℕ} (h1 : 1 ≤ g) (hg : IsSurfaceOfType g 0 S.carrier)
    {x : S.carrier} {θ θ' : FundamentalGroup S.carrier x →* FundamentalGroup S.carrier x}
    (h : FixesCharacters θ) (h' : FixesCharacters θ') :
    (∃ v, ∀ a, θ a = v * a * v⁻¹) ∨
      (g ≤ 2 ∧ ((∃ v, ∀ a, θ' a = v * a * v⁻¹) ∨ ∃ v, ∀ a, θ' a = v * θ a * v⁻¹)) := by
  rcases Nat.lt_or_ge g 2 with hlt | hge
  · obtain rfl : g = 1 := by omega
    obtain ⟨e₁⟩ := nonempty_mulEquiv_surfaceGroup hg x
    obtain ⟨e₂⟩ := CharacterVariety.nonempty_mulEquiv_orientableWord_one
    rcases eq_self_or_eq_inv (e₁.trans e₂) h with hθ | hθ
    · exact .inl ⟨1, fun a => by rw [hθ, one_mul, inv_one, mul_one]⟩
    rcases eq_self_or_eq_inv (e₁.trans e₂) h' with hθ' | hθ'
    · exact .inr ⟨one_le_two, .inl ⟨1, fun a => by rw [hθ', one_mul, inv_one, mul_one]⟩⟩
    · exact .inr ⟨one_le_two, .inr ⟨1, fun a => by rw [hθ', hθ, one_mul, inv_one, mul_one]⟩⟩
  · rcases exists_conj_of_isSurfaceOfType hge hg h h' with hi | ⟨rfl, hi⟩
    exacts [.inl hi, .inr ⟨le_rfl, hi⟩]

variable (hB : InnerActsTrivially S)

include hB in
omit [ConnectedSpace S.carrier] in
/-- A class acting by a conjugation is trivial. -/
theorem mk_eq_one_of_inner {g : ℕ} (h1 : 1 ≤ g) (hg : IsSurfaceOfType g 0 S.carrier)
    {φ : markedDiffeomorphismGroup S.orientation (∅ : Set S.carrier)} {x : S.carrier}
    {θ : FundamentalGroup S.carrier x →* FundamentalGroup S.carrier x}
    (h : IsLoopInducedBy (markedMap φ) θ) {v : FundamentalGroup S.carrier x}
    (hv : ∀ a, θ a = v * a * v⁻¹) : MappingClassGroup.mk S.orientation ∅ φ = 1 := by
  obtain ⟨p, hp⟩ := h.id_of_inner hv
  exact hB g h1 hg φ x p fun a => (hp a).symm

namespace IsCharacterFixing

variable {h h' : MappingClassGroup S.orientation (∅ : Set S.carrier)}

include hB in
/-- From genus three on only the trivial class fixes the characters. -/
theorem eq_one {g : ℕ} (h3 : 3 ≤ g) (hg : IsSurfaceOfType g 0 S.carrier)
    (hh : IsCharacterFixing h) : h = 1 := by
  obtain ⟨φ, rfl⟩ := MappingClassGroup.mk_surjective _ _ h
  obtain ⟨x⟩ : Nonempty S.carrier := ConnectedSpace.toNonempty
  obtain ⟨θ, hθ⟩ := exists_isLoopInducedBy φ x
  have hf := hh φ rfl x θ hθ
  rcases exists_conj_or_exceptional (by omega) hg hf hf with ⟨v, hv⟩ | ⟨hle, -⟩
  exacts [mk_eq_one_of_inner hB (by omega) hg hθ hv, absurd hle (by omega)]

include hB in
/-- The classes fixing the characters are involutions. -/
theorem mul_self {g : ℕ} (h1 : 1 ≤ g) (hg : IsSurfaceOfType g 0 S.carrier)
    (hh : IsCharacterFixing h) : h * h = 1 := by
  obtain ⟨φ, rfl⟩ := MappingClassGroup.mk_surjective _ _ h
  obtain ⟨x⟩ : Nonempty S.carrier := ConnectedSpace.toNonempty
  obtain ⟨θ, hθ⟩ := exists_isLoopInducedBy φ x
  have hf := hh φ rfl x θ hθ
  have h2 : IsLoopInducedBy (markedMap (φ * φ)) (θ.comp θ) := hθ.comp hθ
  have hf2 : FixesCharacters (θ.comp θ) := fun σ a => (hf σ (θ a)).trans (hf σ a)
  rcases exists_conj_or_exceptional h1 hg hf hf2 with ⟨v, hv⟩ | ⟨-, ⟨v, hv⟩ | ⟨v, hv⟩⟩
  · rw [mk_eq_one_of_inner hB h1 hg hθ hv, one_mul]
  · rw [← map_mul, mk_eq_one_of_inner hB h1 hg h2 hv]
  · rw [mk_eq_one_of_inner hB h1 hg hθ (v := v) fun a => ?_, one_mul]
    obtain ⟨b, rfl⟩ := (bijective_of_isLoopInducedBy hθ).2 a
    exact hv b

include hB in
/-- There is at most one non-trivial class fixing the characters. -/
theorem eq_of_ne_one {g : ℕ} (h1 : 1 ≤ g) (hg : IsSurfaceOfType g 0 S.carrier)
    (hh : IsCharacterFixing h) (hh' : IsCharacterFixing h') (hne : h ≠ 1) (hne' : h' ≠ 1) :
    h' = h := by
  obtain ⟨φ, rfl⟩ := MappingClassGroup.mk_surjective _ _ h
  obtain ⟨φ', rfl⟩ := MappingClassGroup.mk_surjective _ _ h'
  obtain ⟨x⟩ : Nonempty S.carrier := ConnectedSpace.toNonempty
  obtain ⟨θ, hθ⟩ := exists_isLoopInducedBy φ x
  obtain ⟨θ', hθ'⟩ := exists_isLoopInducedBy φ' x
  rcases exists_conj_or_exceptional h1 hg (hh φ rfl x θ hθ) (hh' φ' rfl x θ' hθ') with
    ⟨v, hv⟩ | ⟨-, ⟨v, hv⟩ | ⟨v, hv⟩⟩
  · exact absurd (mk_eq_one_of_inner hB h1 hg hθ hv) hne
  · exact absurd (mk_eq_one_of_inner hB h1 hg hθ' hv) hne'
  obtain rfl : θ' = (MulAut.conj v).toMonoidHom.comp θ := MonoidHom.ext hv
  obtain ⟨η, hη⟩ := exists_isLoopInducedBy φ'⁻¹ x
  obtain ⟨w, hw⟩ := IsLoopInducedBy.exists_conj
    (isLoopInducedBy_id.of_homotopic (f := (markedMap φ'⁻¹).comp (markedMap φ')) (by
      rw [show ContinuousMap.id S.carrier = markedMap (1 : markedDiffeomorphismGroup
        S.orientation (∅ : Set S.carrier)) from rfl]
      exact homotopic_of_mk_eq (φ := φ'⁻¹ * φ') (by simp)))
    (hη.comp hθ')
  refine (inv_mul_eq_one.1 ?_)
  rw [← map_inv, ← map_mul]
  exact mk_eq_one_of_inner hB h1 hg (φ := φ'⁻¹ * φ) (hη.comp (hθ.conj v)) (v := w)
    fun a => by simpa using hw a

/-- The classes fixing the characters are central. -/
theorem mem_center {g : ℕ} (hg : IsSurfaceOfType g 0 S.carrier) (hB : InnerActsTrivially S)
    (hsphere : g = 0 → Subsingleton (MappingClassGroup S.orientation (∅ : Set S.carrier)))
    (hh : IsCharacterFixing h) :
    h ∈ Subgroup.center (MappingClassGroup S.orientation (∅ : Set S.carrier)) := by
  rcases Nat.eq_zero_or_pos g with h0 | h1
  · have := hsphere h0
    rw [Subsingleton.elim h 1]
    exact one_mem _
  by_cases hne : h = 1
  · rw [hne]; exact one_mem _
  refine Subgroup.mem_center_iff.2 fun c => ?_
  have := eq_of_ne_one hB h1 hg hh (hh.conj c) hne fun hc => hne (conj_eq_one_iff.1 hc)
  exact mul_inv_eq_iff_eq_mul.1 this

end IsCharacterFixing

/-- A class not fixing the characters acts non-trivially at all large levels. -/
theorem exists_forall_notMem_ker {h : MappingClassGroup S.orientation (∅ : Set S.carrier)}
    (hh : ¬IsCharacterFixing h) :
    ∃ r₀ : ℕ, 3 ≤ r₀ ∧ ∀ r ≥ r₀, ∀ A : ℂˣ, IsPrimitiveRoot (A : ℂ) (4 * r) →
      h ∉ (quantumRepresentation S.orientation ℂ A).ker := by
  obtain ⟨φ, rfl⟩ := MappingClassGroup.mk_surjective _ _ h
  obtain ⟨r₀, hr₀⟩ := exists_forall_quantumRepresentation_ne_one_of_connected
    (fun Y _ z hz => exists_pairing_ne_zero_of_connected Y
      (fun g =>
        have : SecondCountableTopology (HandlebodyProfile.Surface g) :=
          ChartedSpace.secondCountable_of_sigmaCompact (EuclideanSpace ℝ (Fin 2)) _
        SkeinAlgebra.free _ _ _ finrank_euclideanSpace_fin)
      (fun g => LoopOperator.traceForm_eq_zero_of_spaceBracket_eq_zero) hz)
    φ PowerSeries.C formalParameter (by
      by_contra! hfix
      obtain ⟨x⟩ : Nonempty S.carrier := ConnectedSpace.toNonempty
      exact hh (isCharacterFixing_of_isLoopInducedBy
        (isLoopInducedBy_of_path (markedMap φ) (PathConnectedSpace.somePath _ x))
        (fixesCharacters_of_forall_map_eq finrank_euclideanSpace_fin φ.2.1.1
          (φ : S.carrier ≃ₜ S.carrier).injective φ.2.2.1 _ hfix)))
  exact ⟨max r₀ 3, le_max_right _ _, fun r hr A hA hker =>
    hr₀ r ((le_max_left _ _).trans hr) A hA (MonoidHom.mem_ker.1 hker)⟩

/-- The theorem of Freedman, Walker and Wang, given that inner classes are trivial, that central
classes fix the characters, that involutions fixing the characters are in every kernel, and the
hyperelliptic class of genus two. -/
theorem asymptoticFaithfulness_of_inner_eq_one (S : ClosedOrientedManifold 2)
    [ConnectedSpace S.carrier] (hB : InnerActsTrivially S)
    (hsphere : IsSurfaceOfType 0 0 S.carrier →
      Subsingleton (MappingClassGroup S.orientation (∅ : Set S.carrier)))
    (hcentral : ∀ h ∈ Subgroup.center (MappingClassGroup S.orientation (∅ : Set S.carrier)),
      IsCharacterFixing h)
    (hinvolution : ∀ h : MappingClassGroup S.orientation (∅ : Set S.carrier),
      IsCharacterFixing h → h * h = 1 → ∀ A : ℂˣ, quantumRepresentation S.orientation ℂ A h = 1)
    (hhyperelliptic : IsSurfaceOfType 2 0 S.carrier →
      (∃ ι : MappingClassGroup S.orientation (∅ : Set S.carrier),
        MappingClassGroup.IsHyperellipticInvolution 2 ι) ∧
      ∀ ι : MappingClassGroup S.orientation (∅ : Set S.carrier),
        MappingClassGroup.IsHyperellipticInvolution 2 ι → IsCharacterFixing ι ∧ ι ≠ 1) :
    (∀ h ∈ Subgroup.center (MappingClassGroup S.orientation (∅ : Set S.carrier)),
        ∀ r : ℕ, 3 ≤ r → ∀ A : ℂˣ, IsPrimitiveRoot (A : ℂ) (4 * r) →
          h ∈ (quantumRepresentation S.orientation ℂ A).ker) ∧
      (∀ h ∉ Subgroup.center (MappingClassGroup S.orientation (∅ : Set S.carrier)),
        ∃ r₀ : ℕ, 3 ≤ r₀ ∧ ∀ r ≥ r₀, ∀ A : ℂˣ, IsPrimitiveRoot (A : ℂ) (4 * r) →
          h ∉ (quantumRepresentation S.orientation ℂ A).ker) ∧
      ∀ A : ℕ → ℂˣ, (∀ k ≥ 1, IsPrimitiveRoot (A k : ℂ) (4 * (k + 2))) →
        (⨅ (k : ℕ) (_ : 1 ≤ k), (quantumRepresentation S.orientation ℂ (A k)).ker) =
            Subgroup.center (MappingClassGroup S.orientation (∅ : Set S.carrier)) ∧
          (∀ g : ℕ, 3 ≤ g → IsSurfaceOfType g 0 S.carrier →
            Subgroup.center (MappingClassGroup S.orientation (∅ : Set S.carrier)) = ⊥ ∧
              (⨅ (k : ℕ) (_ : 1 ≤ k), (quantumRepresentation S.orientation ℂ (A k)).ker) = ⊥) ∧
          (IsSurfaceOfType 2 0 S.carrier →
            ∃ ι : MappingClassGroup S.orientation (∅ : Set S.carrier),
              MappingClassGroup.IsHyperellipticInvolution 2 ι ∧
                (∀ ι', MappingClassGroup.IsHyperellipticInvolution 2 ι' → ι' = ι) ∧
                orderOf ι = 2 ∧
                (⨅ (k : ℕ) (_ : 1 ≤ k), (quantumRepresentation S.orientation ℂ (A k)).ker) =
                  Subgroup.zpowers ι) := by
  obtain ⟨g, e, he⟩ := StandardSurface.exists_diffeomorph_standardSurface S
  have : SecondCountableTopology (HandlebodyProfile.Surface g) :=
    ChartedSpace.secondCountable_of_sigmaCompact (EuclideanSpace ℝ (Fin 2)) _
  have hg : IsSurfaceOfType g 0 S.carrier :=
    (StandardSurface.isSurfaceOfType g).of_homeomorph e.toHomeomorph.symm
  have hiff : ∀ h, h ∈ Subgroup.center (MappingClassGroup S.orientation (∅ : Set S.carrier)) ↔
      IsCharacterFixing h := fun h =>
    ⟨hcentral h, fun hh => hh.mem_center hg hB fun h0 => hsphere (h0 ▸ hg)⟩
  have hker : ∀ h ∈ Subgroup.center (MappingClassGroup S.orientation (∅ : Set S.carrier)),
      ∀ A : ℂˣ, quantumRepresentation S.orientation ℂ A h = 1 := fun h hh A => by
    rcases Nat.eq_zero_or_pos g with rfl | h1
    · have := hsphere hg
      rw [Subsingleton.elim h 1, map_one]
    · exact hinvolution h (hcentral h hh) ((hcentral h hh).mul_self hB h1 hg) A
  have hout : ∀ h ∉ Subgroup.center (MappingClassGroup S.orientation (∅ : Set S.carrier)),
      ∃ r₀ : ℕ, 3 ≤ r₀ ∧ ∀ r ≥ r₀, ∀ A : ℂˣ, IsPrimitiveRoot (A : ℂ) (4 * r) →
        h ∉ (quantumRepresentation S.orientation ℂ A).ker := fun h hh =>
    exists_forall_notMem_ker fun hc => hh ((hiff h).2 hc)
  refine ⟨fun h hh r _ A _ => MonoidHom.mem_ker.2 (hker h hh A), hout, fun A hA => ?_⟩
  have hinter : (⨅ (k : ℕ) (_ : 1 ≤ k), (quantumRepresentation S.orientation ℂ (A k)).ker) =
      Subgroup.center (MappingClassGroup S.orientation (∅ : Set S.carrier)) := by
    refine le_antisymm (fun h hh => ?_) (le_iInf₂ fun k _ h hh =>
      MonoidHom.mem_ker.2 (hker h hh (A k)))
    by_contra hc
    obtain ⟨r₀, h3, hr₀⟩ := hout h hc
    simp only [Subgroup.mem_iInf] at hh
    exact hr₀ (r₀ + 2) (by omega) (A r₀) (hA r₀ (by omega)) (hh r₀ (by omega))
  refine ⟨hinter, fun g' h3 hg' => ?_, fun hg2 => ?_⟩
  · have hbot : Subgroup.center (MappingClassGroup S.orientation (∅ : Set S.carrier)) = ⊥ :=
      (Subgroup.eq_bot_iff_forall _).2 fun h hh => (hcentral h hh).eq_one hB h3 hg'
    exact ⟨hbot, hinter.trans hbot⟩
  · obtain ⟨⟨ι, hι⟩, hall⟩ := hhyperelliptic hg2
    obtain ⟨hfix, hne⟩ := hall ι hι
    have hord : orderOf ι = 2 :=
      orderOf_eq_prime (by rw [pow_two, hι.mul_self]) hne
    refine ⟨ι, hι, fun ι' hι' => ?_, hord, hinter.trans ?_⟩
    · exact hfix.eq_of_ne_one hB one_le_two hg2 (hall ι' hι').1 hne (hall ι' hι').2
    refine le_antisymm (fun h hh => ?_) ?_
    · by_cases h1 : h = 1
      · exact h1 ▸ one_mem _
      · rw [hfix.eq_of_ne_one hB one_le_two hg2 (hcentral h hh) hne h1]
        exact Subgroup.mem_zpowers ι
    · rw [Subgroup.zpowers_le]
      exact (hiff ι).2 hfix

end Canon.QuantumRep
