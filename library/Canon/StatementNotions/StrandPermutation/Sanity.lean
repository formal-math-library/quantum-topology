/-
Tests for the permutations of the parallels of a cable.
-/
import Canon.Lasagna.CabledKhR
import Canon.Lemmas.KhovanovStudies.EmptyLink.Value
import Canon.Lemmas.Lasagna.CabledHomology.AnnulusEuler
import Canon.Lemmas.StatementNotions.CapCup.Map
import Canon.Lemmas.StatementNotions.StrandPermutation.Basic
import Canon.Lemmas.StatementNotions.StrandPermutation.Generation
import Canon.Lemmas.StatementNotions.StrandPermutation.TwoColourMaps
import Canon.Models.FurtherNotions.FoamAlgebra.UnlinkValues
import Canon.Models.StatementNotions.CapCup
import Canon.Models.StatementNotions.Torus.Doubling
import Canon.Models.StraightBraid
import Canon.StatementNotions.StrandPermutation

/-!
# Tests for the permutations of the parallels of a cable

* Every permutation of the parallels acts, whatever their directions: braids with every permutation
  that keeps the directions exist, so does the cobordism `⌣ ∘ ⌢`, and the other permutations are
  products.  The identity acts by the identity and products act by composites.
* Where the permutations that keep the directions act through the library's action of braids, they
  act by the same maps here.
* A cable without parallels has the identity for its only map, and not zero.
* On the `gl₂` homology of every cable the torus has the value `2`, so `⌣ ∘ ⌢` squares to twice
  itself.  The exchange of two parallels of opposite directions is therefore an involution, and it
  is `-1` exactly on the classes that are born with the pair.  With the other sign it would not be
  an involution.
* In the theory of two colours, where the torus has the same value, every permutation acts by
  exactly one map, which is computed.  The maps are a faithful action of all permutations.  The
  exchange of two parallels of opposite directions keeps a class where the two have different
  colours and else changes both colours and the sign.
-/

noncomputable section

open scoped Manifold ContDiff DirectSum
open Metric Lasagna FloerLinks.ColouringTheory

namespace StatementNotions.StrandPermutationSanity

open IsStrandPermutation

universe v w

variable {m : ℕ} {L : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) m}
  {T : Knot.Tube L} {c : (Fin m → ℕ) × (Fin m → ℕ)}

section General

variable {R : Type w} [CommRing R] {N : ℕ} {A : Theory.{v} R N}

/-- The maps by which a cobordism acts are determined by it. -/
theorem actsBy_unique {S : SphereLink} {E : Diagram (fun _ : Unit => S) S}
    {f g : ∀ d : ℤ × ℤ, Module.End R (A.space S d)} (hf : ActsBy A E f) (hg : ActsBy A E g) :
    f = g := funext fun d => LinearMap.ext fun v =>
  DirectSum.of_injective (β := fun p => A.space S p) d ((hf d v).symm.trans (hg d v))

/-- A cobordism of Euler characteristic `0` keeps bidegrees, so it acts by some maps. -/
theorem exists_actsBy {S : SphereLink} (E : Diagram (fun _ : Unit => S) S)
    (hE : AlgebraicTopology.eulerCharacteristic E.surface.carrier = 0) : ∃ f, ActsBy A E f := by
  have hd : ∀ d : ℤ × ℤ, (E.surface.degree N fun _ : Unit => d) = d := fun d => by
    simp [Surface.degree, hE, Prod.mk_zero_zero]
  have key : ∀ d : ℤ × ℤ, ∃ f : Module.End R (A.space S d), ∀ v,
      DirectSum.of (fun p => A.space S p) (E.surface.degree N fun _ => d)
          (A.evaluate E (fun _ => d) fun _ => v) = DirectSum.of (fun p => A.space S p) d (f v) := by
    intro d
    have h : ∀ q, q = d → ∀ g : A.space S d →ₗ[R] A.space S q, ∃ f : Module.End R (A.space S d),
        ∀ v, DirectSum.of (fun p => A.space S p) q (g v) =
          DirectSum.of (fun p => A.space S p) d (f v) := by
      rintro q rfl g
      exact ⟨g, fun v => rfl⟩
    exact h _ (hd d) ((MultilinearMap.ofSubsingleton R (A.space S d) _ ()).symm
      (A.evaluate E fun _ => d))
  choose f hf using key
  exact ⟨f, fun d v => hf d v⟩

/-- **Every permutation of the parallels acts**, in every lasagna algebra and whatever the
directions of the parallels. -/
theorem exists_inTheory (σ : ∀ i, Equiv.Perm (Fin (c.1 i) ⊕ Fin (c.2 i))) :
    ∃ f, InTheory A T σ f := by
  refine permutation_induction (P := fun c σ => ∃ f, InTheory A T σ f) ?_ ?_ ?_ c σ
  · intro c τ
    obtain ⟨b, rfl⟩ := exists_cableBraid_perm τ
    obtain ⟨E, hE⟩ := exists_diagram_isBraid T b
    obtain ⟨f, hf⟩ := exists_actsBy (A := A) E hE.eulerCharacteristic_eq
    exact ⟨f, .braid hE hf⟩
  · intro k i
    obtain ⟨E, hE⟩ := exists_capCupDiagram T k i
    obtain ⟨f, hf⟩ := exists_actsBy (A := A) E hE.eulerCharacteristic_eq
    exact ⟨_, .exchange hE hf⟩
  · rintro c σ τ ⟨f, hf⟩ ⟨g, hg⟩
    exact ⟨_, .mul hf hg⟩

/-- Parallels that stand still make a braid, whose cobordism is the product of the cable and the
shell. -/
theorem exists_constantBraid (T : Knot.Tube L) (c : (Fin m → ℕ) × (Fin m → ℕ)) :
    ∃ b : CableBraid c, b.perm = 1 ∧ ∀ E : Diagram (fun _ : Unit => cable T c) (cable T c),
      E.IsBraid T b → E.IsRadial := by
  obtain ⟨R, hR, hle⟩ := exists_norm_point_le (k := c)
  have h1 : ∀ a : Strand c, (1 : CablePerm c).onStrands a = a := fun a => by
    obtain ⟨i, x | x⟩ := a <;> rfl
  refine ⟨⟨1, fun a _ => a.point, fun a => contDiff_const, fun a => ⟨rfl, by rw [h1]⟩,
    fun a ρ _ => (hle a).trans_lt hR, fun a b ρ _ hab h => Strand.point_injective hab h⟩, rfl,
    fun E hE => ⟨1 / 2, by norm_num, by norm_num, hE.1, hE.2.1.trans ?_, hE.2.2.trans ?_⟩⟩
  · rw [BraidShell.carrier_cable_eq]
    ext x
    constructor
    · rintro ⟨a, t, ρ, hρ, rfl⟩
      refine ⟨_, ⟨a, a.direction * t, rfl⟩, ρ, hρ, ?_⟩
      rcases a.direction_eq with h | h <;> simp [strandCurve, h]
    · rintro ⟨_, ⟨a, t, rfl⟩, ρ, hρ, rfl⟩
      exact ⟨a, a.direction * t, ρ, hρ, rfl⟩
  · ext x
    constructor
    · rintro ⟨a, t, ρ, hρ, rfl⟩
      exact ⟨_, ⟨a, t, rfl⟩, ρ, hρ, rfl⟩
    · rintro ⟨_, ⟨a, t, rfl⟩, ρ, hρ, rfl⟩
      exact ⟨a, t, ρ, hρ, rfl⟩

/-- The identity acts by the identity. -/
theorem inTheory_one :
    InTheory A T (1 : ∀ i, Equiv.Perm (Fin (c.1 i) ⊕ Fin (c.2 i))) 1 := by
  obtain ⟨b, hb, hrad⟩ := exists_constantBraid T c
  obtain ⟨E, hE⟩ := exists_diagram_isBraid T b
  have h := InTheory.braid (A := A) (f := 1) hE (A.evaluate_radial' E (hrad E hE))
  have e : (fun i => Equiv.sumCongr (b.perm i).1 (b.perm i).2) =
      (1 : ∀ i, Equiv.Perm (Fin (c.1 i) ⊕ Fin (c.2 i))) := by
    rw [hb]
    exact funext fun i => Equiv.Perm.sumCongr_one
  rwa [e] at h

/-- **The action of the braids.**  Where the braids act through the permutations `τ` that keep the
directions, by maps `ρ τ`, these permutations act by the same maps among all permutations. -/
theorem inTheory_of_braidsActBy
    {ρ : (∀ i, Equiv.Perm (Fin (c.1 i)) × Equiv.Perm (Fin (c.2 i))) →*
      ∀ d : ℤ × ℤ, A.space (cable T c) d ≃ₗ[R] A.space (cable T c) d}
    (h : FurtherTheory.BraidsActBy A T c ρ)
    (τ : ∀ i, Equiv.Perm (Fin (c.1 i)) × Equiv.Perm (Fin (c.2 i))) :
    InTheory A T (fun i => Equiv.sumCongr (τ i).1 (τ i).2)
      fun d => (ρ τ d).toLinearMap := by
  obtain ⟨b, rfl⟩ := exists_cableBraid_perm τ
  obtain ⟨E, hE⟩ := exists_diagram_isBraid T b
  exact .braid hE (h b E hE)

/-- A cable without parallels has the identity for its only map. -/
theorem inTheory_noParallel_iff (hc : IsEmpty (Strand c))
    {σ : ∀ i, Equiv.Perm (Fin (c.1 i) ⊕ Fin (c.2 i))}
    {f : ∀ d, Module.End R (A.space (cable T c) d)} : InTheory A T σ f ↔ f = 1 := by
  constructor
  · intro h
    induction h using InTheory.induction with
    | @braid c b E f hE hf =>
      obtain ⟨b₀, -, hrad⟩ := exists_constantBraid T c
      have e : b.path = b₀.path := funext fun a => isEmptyElim a
      exact actsBy_unique hf (A.evaluate_radial' E (hrad E (by
        rw [Diagram.IsBraid, ← e]
        exact hE)))
    | @exchange c i => exact isEmptyElim (Strand.born c i true)
    | mul _ _ h₁ h₂ => rw [h₁ hc, h₂ hc, mul_one]
  · rintro rfl
    have : σ = 1 := funext fun i => Equiv.ext fun x => isEmptyElim (⟨i, x⟩ : Strand c)
    exact this ▸ inTheory_one

end General

section Khovanov

variable {k : Type} [Field k] {K : {A : Theory.{0} k 2 // FoamCat.IsFoamKhRAlgebra A}}

/-- **Example.**  Every permutation of the parallels acts on the homology of the cable. -/
theorem exists_isStrandPermutation (σ : ∀ i, Equiv.Perm (Fin (c.1 i) ⊕ Fin (c.2 i))) :
    ∃ f, IsStrandPermutation K T σ f :=
  exists_inTheory σ

/-- **Products act by composites.** -/
theorem isStrandPermutation_mul {σ τ : ∀ i, Equiv.Perm (Fin (c.1 i) ⊕ Fin (c.2 i))}
    {f g : ∀ d, Module.End k (K.1.space (cable T c) d)} (hf : IsStrandPermutation K T σ f)
    (hg : IsStrandPermutation K T τ g) :
    IsStrandPermutation K T (σ * τ) (f * g) :=
  .mul hf hg

/-- The identity acts by the identity. -/
theorem isStrandPermutation_one :
    IsStrandPermutation K T (1 : ∀ i, Equiv.Perm (Fin (c.1 i) ⊕ Fin (c.2 i))) 1 :=
  inTheory_one

/-- There are no parallels in the cable without any. -/
theorem isEmpty_strand : IsEmpty (Strand ((0, 0) : (Fin m → ℕ) × (Fin m → ℕ))) :=
  ⟨fun a => a.2.elim (fun j : Fin 0 => j.elim0) fun j : Fin 0 => j.elim0⟩

/-- The homology of the cable without parallels is not zero. -/
theorem exists_ne_zero (K : {A : Theory.{0} k 2 // FoamCat.IsFoamKhRAlgebra A}) (T : Knot.Tube L) :
    ∃ d, ∃ v : K.1.space (cable T (0, 0)) d, v ≠ 0 := by
  have := isEmpty_strand (m := m)
  have e : cable T (0, 0) = emptySphereLink := OrientedFramedLink.ext
    (Set.eq_empty_iff_forall_notMem.2 fun _ h => isEmptyElim h.choose)
    (Set.eq_empty_iff_forall_notMem.2 fun _ h => isEmptyElim h.choose)
  have h : Module.finrank k (K.1.space (cable T (0, 0)) (0, 0)) = 1 := by
    rw [e]
    exact (KhovanovStudies.EmptyLink.finrank_space K.2 _).trans (if_pos rfl)
  have := Module.nontrivial_of_finrank_pos (R := k) (h.symm ▸ one_pos)
  exact ⟨(0, 0), exists_ne 0⟩

/-- **Non-example.**  On the homology of the empty link the identity does not act by zero. -/
theorem not_isStrandPermutation_zero : ¬ IsStrandPermutation K T (c := (0, 0)) 1 0 := fun h => by
  obtain ⟨d, v, hv⟩ := exists_ne_zero K T
  exact hv (LinearMap.congr_fun (congrFun ((inTheory_noParallel_iff isEmpty_strand).1 h) d) v).symm

variable [CharZero k]

/-- **The value of the torus.**  On the homology of a cable `⌣ ∘ ⌢` is a composite `b ∘ a`, where
`a` caps a pair of parallels off and `b` bears it.  Bearing the pair and capping it off gives a
torus, which has the value `2`. -/
theorem exists_halves (K : {A : Theory.{0} k 2 // FoamCat.IsFoamKhRAlgebra A}) (T : Knot.Tube L)
    (c : (Fin m → ℕ) × (Fin m → ℕ)) (i : Fin m) :
    ∃ (b : (⨁ d, K.1.space (cable T c) d) →ₗ[k] ⨁ d, K.1.space (cable T (addPair c i)) d)
      (a : (⨁ d, K.1.space (cable T (addPair c i)) d) →ₗ[k] ⨁ d, K.1.space (cable T c) d),
      (∀ x, a (b x) = (2 : k) • x) ∧ ∀ E, IsCapCup T i E → ∀ f, ActsBy K.1 E f → ∀ d v,
        b (a (DirectSum.of (fun p => K.1.space (cable T (addPair c i)) p) d v)) =
          DirectSum.of (fun p => K.1.space (cable T (addPair c i)) p) d (f d v) := by
  obtain ⟨b, a, ⟨E', hE', h⟩, hab⟩ := exists_factors_two K.2.hasUnlinkValues T c i
  refine ⟨b, a, fun x => LinearMap.congr_fun hab x, fun E hE f hf d v => ?_⟩
  rw [← hf d v, hE.of_evaluate_eq K.1 hE', ← Theory.totalMap_of, h]
  rfl

/-- On the homology of a cable `⌣ ∘ ⌢` squares to twice itself. -/
theorem capCup_mul_self {i : Fin m}
    {E : Diagram (fun _ : Unit => cable T (addPair c i)) (cable T (addPair c i))}
    (hE : IsCapCup T i E) {f : ∀ d, Module.End k (K.1.space (cable T (addPair c i)) d)}
    (hf : ActsBy K.1 E f) : f * f = f + f := by
  obtain ⟨b, a, h2, h⟩ := exists_halves K T c i
  refine funext fun d => LinearMap.ext fun v =>
    DirectSum.of_injective (β := fun p => K.1.space (cable T (addPair c i)) p) d ?_
  show DirectSum.of (fun p => K.1.space (cable T (addPair c i)) p) d (f d (f d v)) =
    DirectSum.of (fun p => K.1.space (cable T (addPair c i)) p) d (f d v + f d v)
  rw [← h E hE f hf, ← h E hE f hf, h2, map_smul, h E hE f hf, map_add, two_smul]

/-- **The exchange on `gl₂` homology.**  The exchange of two parallels of opposite directions by
`id - ⌣ ∘ ⌢` is an involution on the homology of every cable.  It is `-1` exactly on the classes
that are born with the pair, a copy of the homology of the cable without it. -/
theorem exists_exchange (K : {A : Theory.{0} k 2 // FoamCat.IsFoamKhRAlgebra A}) (T : Knot.Tube L)
    (c : (Fin m → ℕ) × (Fin m → ℕ)) (i : Fin m) :
    ∃ s, IsStrandPermutation K T (lastExchange c i) s ∧ s * s = 1 ∧
      ∃ b : (⨁ d, K.1.space (cable T c) d) →ₗ[k] ⨁ d, K.1.space (cable T (addPair c i)) d,
        Function.Injective b ∧ ∀ d v, s d v = -v ↔
          DirectSum.of (fun p => K.1.space (cable T (addPair c i)) p) d v ∈ LinearMap.range b := by
  obtain ⟨E, hE⟩ := exists_capCupDiagram T c i
  obtain ⟨f, hf⟩ := exists_actsBy (A := K.1) E hE.eulerCharacteristic_eq
  obtain ⟨b, a, h2, h⟩ := exists_halves K T c i
  refine ⟨1 - f, .exchange hE hf, ?_, b,
    fun x y e => smul_right_injective _ (two_ne_zero (α := k)) ?_,
    fun d v => ⟨fun e => ⟨(2 : k)⁻¹ • a (DirectSum.of _ d v), ?_⟩, ?_⟩⟩
  · rw [sub_mul, mul_sub, mul_sub, capCup_mul_self hE hf]
    simp
  · exact (h2 x).symm.trans ((congrArg a e).trans (h2 y))
  · have e' : f d v = (2 : k) • v := by
      rw [two_smul, ← sub_eq_iff_eq_add, ← neg_sub, neg_eq_iff_eq_neg]
      exact e
    rw [map_smul, h E hE f hf, e', ← DirectSum.lof_eq_of k, ← map_smul, inv_smul_smul₀ two_ne_zero,
      DirectSum.lof_eq_of]
  · rintro ⟨x, hx⟩
    have e : f d v = v + v := DirectSum.of_injective
      (β := fun p => K.1.space (cable T (addPair c i)) p) d (by
        rw [← h E hE f hf, ← hx, h2, map_smul, hx, map_add, two_smul])
    show v - f d v = -v
    rw [e]
    abel

/-- **The sign of the exchange.**  On the homology of a pair of parallels `id + ⌣ ∘ ⌢` does not
square to the identity. -/
theorem add_capCup_mul_self_ne_one {i : Fin m}
    {E : Diagram (fun _ : Unit => cable T (addPair (0, 0) i)) (cable T (addPair (0, 0) i))}
    (hE : IsCapCup T i E) {f : ∀ d, Module.End k (K.1.space (cable T (addPair (0, 0) i)) d)}
    (hf : ActsBy K.1 E f) : (1 + f) * (1 + f) ≠ 1 := fun e => by
  obtain ⟨b, a, h2, h⟩ := exists_halves K T (0, 0) i
  obtain ⟨d, v, hv⟩ := exists_ne_zero K T
  have hf0 : (2 : k) • (2 : k) • f = 0 := by
    rw [add_mul, mul_add, mul_add, capCup_mul_self hE hf, ← sub_eq_zero] at e
    simpa [two_smul, add_assoc] using e
  rw [smul_eq_zero_iff_right two_ne_zero, smul_eq_zero_iff_right two_ne_zero] at hf0
  have h0 : b ∘ₗ a = 0 := DirectSum.linearMap_ext _ fun d => LinearMap.ext fun v => by
    rw [LinearMap.comp_apply, DirectSum.lof_eq_of, LinearMap.comp_apply, h E hE f hf, hf0]
    exact map_zero _
  have h1 := LinearMap.congr_fun h0 (b (DirectSum.of _ d v))
  rw [LinearMap.comp_apply, h2, map_smul, LinearMap.zero_apply,
    smul_eq_zero_iff_right two_ne_zero] at h1
  have h3 := h2 (DirectSum.of _ d v)
  rw [h1, map_zero, eq_comm, smul_eq_zero_iff_right two_ne_zero] at h3
  exact hv (DirectSum.of_injective (β := fun p => K.1.space (cable T (0, 0)) p) d
    (h3.trans (map_zero _).symm))

end Khovanov

section TwoColours

/-- **Exactly one map.**  In the theory of two colours every permutation acts by exactly one map,
which moves colours: a parallel that comes to run the other way gets the other colour, with a
sign. -/
theorem inTheory_colouringTheory_iff {R : Type} [CommRing R]
    (σ : ∀ i, Equiv.Perm (Fin (c.1 i) ⊕ Fin (c.2 i)))
    (f : ∀ d, Module.End R ((colouringTheory ℤˣ R).space (cable T c) d)) :
    InTheory (colouringTheory ℤˣ R) T σ f ↔ f = TwoColours.act R T σ := by
  refine ⟨TwoColours.eq_act, ?_⟩
  rintro rfl
  obtain ⟨g, hg⟩ := exists_inTheory (A := colouringTheory ℤˣ R) (T := T) σ
  exact TwoColours.eq_act hg ▸ hg

/-- **The whole symmetric group.**  In this theory the maps are a faithful action of all
permutations of the parallels, whatever their directions. -/
theorem exists_inTheory_colouringTheory_hom {R : Type} [CommRing R] [Nontrivial R] :
    ∃ ρ : (∀ i, Equiv.Perm (Fin (c.1 i) ⊕ Fin (c.2 i))) →*
        ∀ d, Module.End R ((colouringTheory ℤˣ R).space (cable T c) d),
      Function.Injective ρ ∧
        ∀ σ f, InTheory (colouringTheory ℤˣ R) T σ f ↔ f = ρ σ :=
  ⟨⟨⟨TwoColours.act R T, TwoColours.act_one T⟩, TwoColours.act_mul T⟩, TwoColours.act_injective T,
    fun σ f => inTheory_colouringTheory_iff σ f⟩

/-- **An involution.**  In this theory the exchange of two parallels of opposite directions by
`id - ⌣ ∘ ⌢` squares to the identity. -/
theorem exchange_mul_self {R : Type} [CommRing R] {i : Fin m}
    {f : ∀ d, Module.End R ((colouringTheory ℤˣ R).space (cable T (addPair c i)) d)}
    (hf : InTheory (colouringTheory ℤˣ R) T (lastExchange c i) f) :
    f * f = 1 := by
  have h : lastExchange c i * lastExchange c i = 1 := by
    rw [lastExchange, ← Pi.mulSingle_mul, Equiv.swap_mul_self, Pi.mulSingle_one]
  rw [(inTheory_colouringTheory_iff _ _).1 hf, ← TwoColours.act_mul, h, TwoColours.act_one]

/-- **The exchange of two parallels of opposite directions** keeps a class where the two have
different colours.  Where they have one colour it gives both the other one, with the sign `-1`. -/
theorem exchange_colouringTheory {R : Type} [CommRing R] {i : Fin m}
    {f : ∀ d, Module.End R ((colouringTheory ℤˣ R).space (cable T (addPair c i)) d)}
    (hf : InTheory (colouringTheory ℤˣ R) T (lastExchange c i) f) (d : ℤ × ℤ)
    (v : (colouringTheory ℤˣ R).space (cable T (addPair c i)) d)
    (e : LocallyConstant (cable T (addPair c i)).carrier ℤˣ) :
    f d v e =
      if colours T e (Strand.born c i true) = colours T e (Strand.born c i false) then
        -v ((colours T).symm
          (withPairColour c i (colours T e) (-colours T e (Strand.born c i true))))
      else v e := by
  rw [(inTheory_colouringTheory_iff _ _).1 hf]
  exact TwoColours.act_exchange_apply (TwoColours.isExchange_mulSingle c i) T d v e

end TwoColours

end StatementNotions.StrandPermutationSanity

end
