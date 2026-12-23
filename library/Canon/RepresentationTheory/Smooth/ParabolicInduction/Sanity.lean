import Canon.RepresentationTheory.Smooth.ParabolicInduction
import Canon.AlgebraicGeometry.Group.Affine.Basic.Sanity
import Canon.AlgebraicGeometry.Group.Reductive.ParabolicSubgroup.Sanity
import Mathlib.RepresentationTheory.Coinvariants
import Mathlib.Tactic.Module

universe u

open CategoryTheory MeasureTheory Representation
open scoped NNReal

noncomputable section

namespace Representation.ParabolicInductionSanity

/-- The modular character of a commutative locally compact group is trivial. -/
theorem modularCharacter_eq_one_of_comm {H : Type*} [Group H] [TopologicalSpace H]
    [IsTopologicalGroup H] [LocallyCompactSpace H] (hH : ∀ a b : H, a * b = b * a) (h : H) :
    Measure.modularCharacter h = 1 := by
  borelize H
  change Measure.modularCharacterFun h = 1
  rw [Measure.modularCharacterFun_eq_haarScalarFactor Measure.haar h]
  have e : Measure.map (· * h) (Measure.haar : Measure H) = Measure.map (h * ·) Measure.haar := by
    congr 1; funext x; exact hH x h
  simp only [e, map_mul_left_eq_self, Measure.haarScalarFactor_self]

/-- A one-point space is locally compact. -/
theorem locallyCompactSpace_of_subsingleton {X : Type*} [TopologicalSpace X] [Subsingleton X] :
    LocallyCompactSpace X :=
  ⟨fun _ n hn => ⟨n, hn, subset_rfl, n.toFinite.isCompact⟩⟩

/-- The trivial representation of any group on `ℂ` is irreducible. -/
theorem isIrreducible_trivial (H : Type*) [Group H] : (trivial ℂ H ℂ).IsIrreducible where
  exists_pair_ne := ⟨⊥, ⊤, fun h => one_ne_zero ((Submodule.mem_bot ℂ).1
    ((congrArg Subrepresentation.toSubmodule h).symm ▸ Submodule.mem_top : (1 : ℂ) ∈
      (⊥ : Subrepresentation (trivial ℂ H ℂ)).toSubmodule))⟩
  eq_bot_or_eq_top s := (eq_bot_or_eq_top s.toSubmodule).imp
    (fun h => Subrepresentation.toSubmodule_injective h)
    (fun h => Subrepresentation.toSubmodule_injective h)

/-- `ℝ` has no compact open subgroup (an open subgroup is closed, hence all of the connected `ℝ`,
which is not compact). -/
theorem not_exists_compact_open_real (N₀ : Subgroup (Multiplicative ℝ)) :
    ¬ (IsCompact (N₀ : Set (Multiplicative ℝ)) ∧ IsOpen (N₀ : Set (Multiplicative ℝ))) := by
  rintro ⟨hc, ho⟩
  have : ConnectedSpace (Multiplicative ℝ) := inferInstanceAs (ConnectedSpace ℝ)
  have : NoncompactSpace (Multiplicative ℝ) := inferInstanceAs (NoncompactSpace ℝ)
  have hu := (IsClopen.eq_univ ⟨N₀.isClosed_of_isOpen ho, ho⟩ ⟨1, N₀.one_mem⟩)
  exact noncompact_univ _ (hu ▸ hc)

/-- `δ^{1/2}(h)² = δ(h)`: the character is the square root of the modulus, not the modulus. -/
theorem sqrtModularCharacter_mul_self {H : Type*} [Group H] [TopologicalSpace H]
    [IsTopologicalGroup H] [LocallyCompactSpace H] (h : H) :
    (Measure.sqrtModularCharacter H h : ℂ) * Measure.sqrtModularCharacter H h =
      ((Measure.modularCharacter h : ℝ) : ℂ) := by
  show ((NNReal.sqrt (Measure.modularCharacter h) : ℝ) : ℂ) *
    ((NNReal.sqrt (Measure.modularCharacter h) : ℝ) : ℂ) = _
  rw [← Complex.ofReal_mul, ← NNReal.coe_mul, NNReal.mul_self_sqrt]

/-- On a commutative (unimodular) group `δ^{1/2} = 1`. -/
theorem sqrtModularCharacter_of_comm {H : Type*} [Group H] [TopologicalSpace H]
    [IsTopologicalGroup H] [LocallyCompactSpace H] (hH : ∀ a b : H, a * b = b * a) (h : H) :
    Measure.sqrtModularCharacter H h = 1 :=
  Units.ext (by
    show ((NNReal.sqrt (Measure.modularCharacter h) : ℝ) : ℂ) = 1
    rw [modularCharacter_eq_one_of_comm hH, NNReal.sqrt_one, NNReal.coe_one, Complex.ofReal_one])

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {U : Type*} [AddCommGroup U] [Module ℂ U]

/-- For `G` commutative, `P = G`, `N = 1`: `σ δ_P^{1/2}` is `σ` (through `G ≅ G/1`). -/
theorem normalizedInducingRep_top_bot (hG : ∀ a b : G, a * b = b * a)
    [LocallyCompactSpace (⊤ : Subgroup G)]
    (σ : Representation ℂ ((⊤ : Subgroup G) ⧸ (⊥ : Subgroup (⊤ : Subgroup G))) U)
    (p : (⊤ : Subgroup G)) :
    (⊤ : Subgroup G).normalizedInducingRep ⊥ σ p = σ (QuotientGroup.mk p) := by
  show (Measure.sqrtModularCharacter _ p : ℂ) • σ (QuotientGroup.mk p) = _
  rw [sqrtModularCharacter_of_comm (fun a b => Subtype.ext (hG (a : G) b)), Units.val_one, one_smul]

/-- Every `f ∈ i_P^G σ` satisfies `f(pg) = δ_P(p)^{1/2} σ(pN) f(g)` (the normalization `+1/2`). -/
theorem normalizedInduction_mem_apply (P : Subgroup G) [LocallyCompactSpace P] (N : Subgroup P)
    [N.Normal] (σ : Representation ℂ (P ⧸ N) U) (f : G → U)
    (hf : f ∈ P.smoothInductionSpace (P.normalizedInducingRep N σ)) (p : P) (g : G) :
    f (p * g) = ((NNReal.sqrt (Measure.modularCharacter p) : ℝ) : ℂ) •
      σ (QuotientGroup.mk p) (f g) := by
  refine Submodule.iSup_induction _ (motive := fun f : G → U => f (p * g) =
      ((NNReal.sqrt (Measure.modularCharacter p) : ℝ) : ℂ) • σ (QuotientGroup.mk p) (f g)) hf
    (fun K f hf => (hf.1 p g).trans rfl) ?_ ?_
  · simp only [Pi.zero_apply, map_zero, smul_zero]
  · intro x y hx hy
    simp only [Pi.add_apply, hx, hy, map_add, smul_add]

/-- `i_G^G σ = σ` for `G` commutative (unimodular), `P = G`, `N = 1`: evaluation at `1`
intertwines the action of `g` on `i_G^G σ` with `σ(g)`. -/
theorem normalizedInduction_top_apply_one (hG : ∀ a b : G, a * b = b * a)
    [LocallyCompactSpace (⊤ : Subgroup G)]
    (σ : Representation ℂ ((⊤ : Subgroup G) ⧸ (⊥ : Subgroup (⊤ : Subgroup G))) U) (g : G)
    (f : (⊤ : Subgroup G).smoothInductionSpace ((⊤ : Subgroup G).normalizedInducingRep ⊥ σ)) :
    ((⊤ : Subgroup G).normalizedInduction ⊥ σ g f : G → U) 1 =
      σ (QuotientGroup.mk ⟨g, Subgroup.mem_top g⟩) ((f : G → U) 1) := by
  have h := normalizedInduction_mem_apply _ _ σ f.1 f.2 ⟨g, Subgroup.mem_top g⟩ 1
  have hc : ∀ a b : (⊤ : Subgroup G), a * b = b * a := fun a b => Subtype.ext (hG a b)
  simp only [modularCharacter_eq_one_of_comm hc, NNReal.sqrt_one,
    NNReal.coe_one, Complex.ofReal_one, one_smul, mul_one] at h
  exact (congrArg f.1 (one_mul g)).trans h

/-- `i_G^G σ ≅ σ` for `G` commutative (unimodular) and totally disconnected,
`P = G`, `N = 1`, `σ` smooth: `f ↦ f(1)` is bijective, with inverse `u ↦ (g ↦ σ(g)u)`. -/
theorem nonempty_equiv_normalizedInduction_top (hG : ∀ a b : G, a * b = b * a)
    [LocallyCompactSpace (⊤ : Subgroup G)]
    (htd : ∀ W ∈ nhds (1 : G), ∃ K : Subgroup G, IsCompact (K : Set G) ∧ IsOpen (K : Set G) ∧
      (K : Set G) ⊆ W)
    (σ : Representation ℂ G U) (hσ : σ.IsSmooth) :
    Nonempty (((⊤ : Subgroup G).normalizedInduction ⊥
      (σ.comp ((QuotientGroup.quotientBot.trans Subgroup.topEquiv :
        ((⊤ : Subgroup G) ⧸ (⊥ : Subgroup (⊤ : Subgroup G))) ≃* G) : _ →* G))).Equiv σ) := by
  let σ' : Representation ℂ ((⊤ : Subgroup G) ⧸ (⊥ : Subgroup (⊤ : Subgroup G))) U :=
    σ.comp ((QuotientGroup.quotientBot.trans Subgroup.topEquiv :
      ((⊤ : Subgroup G) ⧸ (⊥ : Subgroup (⊤ : Subgroup G))) ≃* G) : _ →* G)
  have hev (f : (⊤ : Subgroup G).smoothInductionSpace
      ((⊤ : Subgroup G).normalizedInducingRep ⊥ σ')) (g : G) :
      (f : G → U) g = σ g ((f : G → U) 1) :=
    (congrArg f.1 (one_mul g)).symm.trans (normalizedInduction_top_apply_one hG σ' g f)
  have hmem (u : U) : (fun g => σ g u) ∈
      (⊤ : Subgroup G).smoothInductionSpace ((⊤ : Subgroup G).normalizedInducingRep ⊥ σ') := by
    obtain ⟨K', hK'o, hK'⟩ := hσ u
    obtain ⟨K, hKc, hKo, hKs⟩ := htd K' (hK'o.mem_nhds K'.one_mem)
    refine Submodule.mem_iSup_of_mem ⟨K, hKc, hKo⟩ ⟨fun p g => ?_, fun g k hk => ?_⟩
    · rw [normalizedInducingRep_top_bot hG]
      show σ (p * g) u = σ p (σ g u)
      rw [map_mul, Module.End.mul_apply]
    · show σ (g * k) u = σ g u
      rw [map_mul, Module.End.mul_apply, hK' k (hKs hk)]
  refine ⟨.mk
    { toFun := fun f => (f : G → U) 1
      invFun := fun u => ⟨_, hmem u⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl
      left_inv := fun f => Subtype.ext (funext fun g => (hev f g).symm)
      right_inv := fun u => by simp only [map_one, Module.End.one_apply] } fun g =>
    LinearMap.ext fun f => ?_⟩
  exact normalizedInduction_top_apply_one hG σ' g f

/-- `i_P^G` on morphisms preserves identities. -/
theorem normalizedInductionMap_id (P : Subgroup G) [LocallyCompactSpace P] (N : Subgroup P)
    [N.Normal] (σ : Representation ℂ (P ⧸ N) U) :
    P.normalizedInductionMap N (IntertwiningMap.id σ) = IntertwiningMap.id _ :=
  IntertwiningMap.ext (LinearMap.ext fun _ => rfl)

/-- `i_P^G` on morphisms preserves composition: `i_P^G (T' ∘ T) = i_P^G T' ∘ i_P^G T`. -/
theorem normalizedInductionMap_comp (P : Subgroup G) [LocallyCompactSpace P] (N : Subgroup P)
    [N.Normal] {U' U'' : Type*} [AddCommGroup U'] [Module ℂ U'] [AddCommGroup U'']
    [Module ℂ U''] {σ : Representation ℂ (P ⧸ N) U} {σ' : Representation ℂ (P ⧸ N) U'}
    {σ'' : Representation ℂ (P ⧸ N) U''} (T' : σ'.IntertwiningMap σ'')
    (T : σ.IntertwiningMap σ') :
    P.normalizedInductionMap N (T'.comp T) =
      (P.normalizedInductionMap N T').comp (P.normalizedInductionMap N T) :=
  IntertwiningMap.ext (LinearMap.ext fun _ => rfl)

/-- Under `i_G^G σ ≅ σ` (`G` commutative), `i_G^G T` is `T`: `(i_G^G T)(f)(g) = σ'(g) T(f(1))`. -/
theorem normalizedInductionMap_top_apply_one (hG : ∀ a b : G, a * b = b * a)
    [LocallyCompactSpace (⊤ : Subgroup G)] {U' : Type*} [AddCommGroup U'] [Module ℂ U']
    {σ : Representation ℂ ((⊤ : Subgroup G) ⧸ (⊥ : Subgroup (⊤ : Subgroup G))) U}
    {σ' : Representation ℂ ((⊤ : Subgroup G) ⧸ (⊥ : Subgroup (⊤ : Subgroup G))) U'}
    (T : σ.IntertwiningMap σ') (g : G)
    (f : (⊤ : Subgroup G).smoothInductionSpace ((⊤ : Subgroup G).normalizedInducingRep ⊥ σ)) :
    ((⊤ : Subgroup G).normalizedInductionMap ⊥ T f : G → U') g =
      σ' (QuotientGroup.mk ⟨g, Subgroup.mem_top g⟩) (T ((f : G → U) 1)) := by
  rw [← T.isIntertwining, ← normalizedInduction_top_apply_one hG σ g f]
  show T ((f : G → U) g) = T ((f : G → U) (1 * g))
  rw [one_mul]

/-- On a one-point group `G`, `i_P^G σ` is `U` with the (necessarily trivial) action of `G`. -/
theorem nonempty_equiv_normalizedInduction_of_subsingleton [Subsingleton G] (P : Subgroup G)
    [LocallyCompactSpace P] (N : Subgroup P) [N.Normal] (σ : Representation ℂ (P ⧸ N) U) :
    Nonempty ((P.normalizedInduction N σ).Equiv (trivial ℂ G U)) := by
  have hmem (u : U) : (fun _ : G => u) ∈ P.smoothInductionSpace (P.normalizedInducingRep N σ) :=
    Submodule.mem_iSup_of_mem ⟨⊤, isCompact_univ, isOpen_univ⟩
      ⟨fun p _ => by rw [Subsingleton.elim p 1, map_one]; rfl, fun _ _ _ => rfl⟩
  refine ⟨.mk
    { toFun := fun f => (f : G → U) 1
      invFun := fun u => ⟨_, hmem u⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl
      left_inv := fun f => Subtype.ext (funext fun g => by rw [Subsingleton.elim g 1])
      right_inv := fun _ => rfl } fun g => LinearMap.ext fun f => ?_⟩
  show f.1 (1 * g) = f.1 1
  rw [Subsingleton.elim (1 * g) 1]

/-- On a one-point group the zero representation is not induced from an irreducible `σ`: `σ`
is non-zero, and `i_P^G σ ≅ σ` as spaces. -/
theorem not_isNormalizedInductionOfIrreducible_of_subsingleton [Subsingleton G] {V : Type*}
    [AddCommGroup V] [Module ℂ V] [Subsingleton V] (P : Subgroup G) [LocallyCompactSpace P]
    (N : Subgroup P) [N.Normal] (ρ : Representation ℂ G V) :
    ¬ P.IsNormalizedInductionOfIrreducible N ρ := by
  rintro ⟨W, _, _, σ, -, hσ, ⟨e⟩⟩
  obtain ⟨e'⟩ := nonempty_equiv_normalizedInduction_of_subsingleton P N σ
  have : Subsingleton W := (e.toLinearEquiv.trans e'.toLinearEquiv).symm.toEquiv.subsingleton
  exact bot_ne_top (Subrepresentation.toSubmodule_injective (Subsingleton.elim _ _) :
    (⊥ : Subrepresentation σ) = ⊤)

/-- The zero representation of the trivial group is not induced from an irreducible of
`P/N = 1`. -/
theorem not_isNormalizedInductionOfIrreducible_zero :
    ¬ (⊤ : Subgroup PUnit.{1}).IsNormalizedInductionOfIrreducible ⊤
      (trivial ℂ PUnit.{1} PUnit.{1}) :=
  not_isNormalizedInductionOfIrreducible_of_subsingleton _ _ _

/-- `⟨1, id⟩* = 1` for the trivial representation of the trivial group on `ℂ`. -/
theorem twistedPairing_punit :
    twistedPairing (trivial ℂ PUnit.{1} ℂ) 1
      ⟨LinearMap.id, ⊤, isOpen_univ, fun k _ => by rw [Subsingleton.elim k 1, map_one]; rfl⟩ =
      1 :=
  rfl

/-- `⟨δ^{1/2}σ(p)u, δ^{1/2}σ̃(p)ũ⟩* = δ_P(p) ⟨u, ũ⟩*`: the pairing is a `P`-map into `δ_P`. -/
theorem twistedPairing_equivariant (P : Subgroup G) [LocallyCompactSpace P] (N : Subgroup P)
    [N.Normal] (σ : Representation ℂ (P ⧸ N) U) (p : P) (u : U) (l : σ.smoothDual)
    (hl : Representation.dual σ (QuotientGroup.mk p) (l : Module.Dual ℂ U) ∈ σ.smoothDual) :
    twistedPairing σ ((Measure.sqrtModularCharacter P p : ℂ) • σ (QuotientGroup.mk p) u)
        ((Measure.sqrtModularCharacter P p : ℂ) • ⟨_, hl⟩) =
      ((Measure.modularCharacter p : ℝ) : ℂ) * twistedPairing σ u l := by
  have h1 : σ (QuotientGroup.mk p)⁻¹ (σ (QuotientGroup.mk p) u) = u := by
    rw [← Module.End.mul_apply, ← map_mul, inv_mul_cancel, map_one, Module.End.one_apply]
  simp only [twistedPairing, smoothPairing_apply, map_smul,
    LinearMap.smul_apply, dual_apply, Module.Dual.transpose_apply, LinearMap.comp_apply, h1,
    smul_eq_mul, ← mul_assoc, sqrtModularCharacter_mul_self]

/-- The sign representation `u ↦ u` of `ℤˣ = {±1}` on `ℂ`. -/
def signRep : Representation ℂ ℤˣ ℂ :=
  Representation.twist (trivial ℂ ℤˣ ℂ) (Units.map (Int.castRingHom ℂ).toMonoidHom)

/-- `-1 ∈ ℤˣ` acts by `-1` in the sign representation. -/
theorem signRep_neg_one : signRep (-1) = -1 :=
  LinearMap.ext fun v => by
    simp only [signRep, RingHom.toMonoidHom_eq_coe, twist_apply, Units.map_neg, map_one,
      Units.val_neg, Units.val_one, isTrivial_def, neg_smul, one_smul, LinearMap.neg_apply,
      LinearMap.id_coe, id_eq, Module.End.one_apply]

/-- If `N` acts trivially on `V` then `V(N) = 0`. -/
theorem degenerateSubspace_eq_bot_of_trivial {N V : Type*} [Group N] [TopologicalSpace N]
    [AddCommGroup V] [Module ℂ V] (ρ : Representation ℂ N V) (h : ∀ n, ρ n = 1) :
    degenerateSubspace ρ = ⊥ :=
  iSup_eq_bot.2 fun _ => Submodule.span_eq_bot.2 (by
    rintro _ ⟨k, -, v, rfl⟩; rw [h, Module.End.one_apply, sub_self])

/-- `V(N) = Coinvariants.ker ρ` (Mathlib's span of the `ρ(n)v - v`, `n ∈ N`) when every `n ∈ N`
lies in a compact open subgroup (the source's hypothesis on `N`). -/
theorem degenerateSubspace_eq_coinvariantsKer {N V : Type*} [Group N] [TopologicalSpace N]
    [AddCommGroup V] [Module ℂ V] (ρ : Representation ℂ N V)
    (hN : ∀ n : N, ∃ N₀ : Subgroup N, IsCompact (N₀ : Set N) ∧ IsOpen (N₀ : Set N) ∧ n ∈ N₀) :
    degenerateSubspace ρ = Coinvariants.ker ρ := by
  refine le_antisymm (iSup_le fun _ => Submodule.span_le.2 ?_) (Submodule.span_le.2 ?_)
  · rintro _ ⟨k, -, v, rfl⟩
    exact Coinvariants.sub_mem_ker k v
  · rintro _ ⟨⟨n, v⟩, rfl⟩
    obtain ⟨N₀, hc, ho, hn⟩ := hN n
    exact Submodule.mem_iSup_of_mem ⟨N₀, hc, ho⟩ (Submodule.subset_span ⟨n, hn, v, rfl⟩)

/-- Degenerate case: `ℝ` has no compact open subgroup, so `V(ℝ) = 0` for every character `χ`,
non-trivial ones included (there `Coinvariants.ker = V`). -/
theorem degenerateSubspace_real (χ : Multiplicative ℝ →* ℂˣ) :
    degenerateSubspace (Representation.twist (trivial ℂ (Multiplicative ℝ) ℂ) χ) = ⊥ :=
  iSup_eq_bot.2 fun N₀ => absurd N₀.2 (not_exists_compact_open_real N₀.1)

/-- If some element of a compact open subgroup acts by `-1`, then `V(N) = V`. -/
theorem degenerateSubspace_eq_top_of_neg {N V : Type*} [Group N] [TopologicalSpace N]
    [AddCommGroup V] [Module ℂ V] (ρ : Representation ℂ N V) (N₀ : Subgroup N)
    (hc : IsCompact (N₀ : Set N)) (ho : IsOpen (N₀ : Set N)) (n : N) (hn : n ∈ N₀)
    (h : ρ n = -1) : degenerateSubspace ρ = ⊤ := by
  refine eq_top_iff.2 fun w _ => Submodule.mem_iSup_of_mem ⟨N₀, hc, ho⟩
    (Submodule.subset_span ⟨n, hn, -(1 / 2 : ℂ) • w, ?_⟩)
  rw [h, LinearMap.neg_apply, Module.End.one_apply]
  module

/-- `V(ℤˣ) = V` for the sign representation. -/
theorem degenerateSubspace_signRep : degenerateSubspace signRep = ⊤ :=
  degenerateSubspace_eq_top_of_neg _ ⊤ isCompact_univ isOpen_univ (-1)
    (Subgroup.mem_top _) signRep_neg_one

/-- The Jacquet module of the sign representation of `P = N = ℤˣ` is zero. -/
theorem subsingleton_jacquet_signRep :
    Subsingleton (ℂ ⧸ degenerateSubspace (signRep.comp (⊤ : Subgroup ℤˣ).subtype)) :=
  Submodule.Quotient.subsingleton_iff.2 (degenerateSubspace_eq_top_of_neg _ ⊤ isCompact_univ
    isOpen_univ ⟨-1, Subgroup.mem_top _⟩ (Subgroup.mem_top _) signRep_neg_one)

variable {P V : Type*} [Group P] [TopologicalSpace P] [IsTopologicalGroup P] [AddCommGroup V]
  [Module ℂ V]

/-- `pN ∈ P/N` acts on `V_N` through `π(p)`: `π_N(pN)(v + V(N)) = π(p)v + V(N)`. -/
theorem jacquetModule_mk (ρ : Representation ℂ P V) (N : Subgroup P) [N.Normal]
    (hN : ∀ n : N, ∃ N₀ : Subgroup N, IsCompact (N₀ : Set N) ∧ IsOpen (N₀ : Set N) ∧ n ∈ N₀)
    (p : P) (v : V) :
    jacquetModule ρ N hN (QuotientGroup.mk p) (Submodule.Quotient.mk v) =
      Submodule.Quotient.mk (ρ p v) :=
  rfl

/-- Under `hN`, the Jacquet module is Mathlib's `P/N`-representation on the `N`-coinvariants,
`quotientToCoinvariants`, through `V(N) = Coinvariants.ker`. -/
theorem nonempty_equiv_jacquetModule_quotientToCoinvariants (ρ : Representation ℂ P V)
    (N : Subgroup P) [N.Normal]
    (hN : ∀ n : N, ∃ N₀ : Subgroup N, IsCompact (N₀ : Set N) ∧ IsOpen (N₀ : Set N) ∧ n ∈ N₀) :
    Nonempty ((jacquetModule ρ N hN).Equiv (quotientToCoinvariants ρ N)) :=
  ⟨.mk (Submodule.quotEquivOfEq _ _ (degenerateSubspace_eq_coinvariantsKer _ hN)) fun g =>
    QuotientGroup.induction_on g fun _ => Submodule.linearMap_qext _ (LinearMap.ext fun _ => rfl)⟩

omit [IsTopologicalGroup P] in
/-- If `N` acts trivially then `V → V_N` is injective: `V_N = V`. -/
theorem injective_mkQ_of_trivial (ρ : Representation ℂ P V) (N : Subgroup P)
    (h : ∀ n ∈ N, ρ n = 1) : Function.Injective (degenerateSubspace (ρ.comp N.subtype)).mkQ := by
  rw [← LinearMap.ker_eq_bot, Submodule.ker_mkQ]
  exact degenerateSubspace_eq_bot_of_trivial _ fun n => h n n.2

end Representation.ParabolicInductionSanity

