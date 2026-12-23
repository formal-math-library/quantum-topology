import Canon.Topology.Homotopy.HomotopyGroup.Action
import Mathlib.RepresentationTheory.Homological.GroupCohomology.LowDegree

universe u v w

namespace ContinuousMap.HomotopicAlong.Sanity

variable {X : Type u} {Y : Type v} [TopologicalSpace X] [TopologicalSpace Y] {y : Y}

/-- Every element of `π₁(Y, y)` is the class of a loop. -/
theorem exists_mk (α : FundamentalGroup.Concat Y y) :
    ∃ a : Path y y, FundamentalGroup.Concat.mk a = α := by
  induction α using MulOpposite.rec' with
  | h p =>
    obtain ⟨a, ha⟩ := Path.Homotopic.Quotient.mk_surjective (FundamentalGroup.toPath p)
    refine ⟨a, ?_⟩
    change MulOpposite.op (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk a)) = _
    rw [ha]

/-- Degenerate case: a map sending `A` to `y` is homotopic to itself along the trivial class
(the constant homotopy). Catches a relation that forgets the track condition only in its
identity case. Catalogue: ht-def-action-of-pi-1-y-on-x-y. -/
theorem one_self {A : Set X} {f : C(X, Y)} (hf : ∀ x ∈ A, f x = y) :
    HomotopicAlong (1 : FundamentalGroup.Concat Y y) A f f :=
  ⟨Homotopy.refl f, Path.refl y, rfl, fun t x hx => by simp [hf x hx]⟩

/-- Homotopies along `α` and then along `β` compose to a homotopy along `α * β` (first `α`, then
`β`, the field's product). Fails if the track is read as `α⁻¹` or in Mathlib's functional order.
Catalogue: ht-def-action-of-pi-1-y-on-x-y. -/
theorem trans {α β : FundamentalGroup.Concat Y y} {A : Set X} {f g k : C(X, Y)}
    (h₁ : HomotopicAlong α A f g) (h₂ : HomotopicAlong β A g k) :
    HomotopicAlong (α * β) A f k := by
  obtain ⟨H, a, rfl, hH⟩ := h₁
  obtain ⟨G, b, rfl, hG⟩ := h₂
  refine ⟨H.trans G, a.trans b, rfl, fun t x hx => ?_⟩
  rw [Homotopy.trans_apply, Path.trans_apply]
  split_ifs
  · exact hH _ x hx
  · exact hG _ x hx

/-- Reversing a homotopy along `α` gives a homotopy along `α⁻¹`.
Catalogue: ht-def-action-of-pi-1-y-on-x-y. -/
theorem symm {α : FundamentalGroup.Concat Y y} {A : Set X} {f g : C(X, Y)}
    (h : HomotopicAlong α A f g) : HomotopicAlong α⁻¹ A g f := by
  obtain ⟨H, a, rfl, hH⟩ := h
  exact ⟨H.symm, a.symm, rfl, fun t x hx => hH (unitInterval.symm t) x hx⟩

/-- Every loop class moves the constant map at `y` to itself: on `X = *` the action on the
one-point set `[*, Y]` is trivial although every `α` is realised. Fails if the homotopy is
required to be based (track trivial). Catalogue: ht-def-action-of-pi-1-y-on-x-y. -/
theorem const (α : FundamentalGroup.Concat Y y) (A : Set X) :
    HomotopicAlong α A (ContinuousMap.const X y) (ContinuousMap.const X y) := by
  obtain ⟨a, rfl⟩ := exists_mk α
  exact ⟨a.toHomotopyConst, a, rfl, fun t x _ => rfl⟩

end ContinuousMap.HomotopicAlong.Sanity

namespace ContinuousMap.BasedMap.SMulRel.Sanity

open ContinuousMap.HomotopicAlong.Sanity

variable {X : Type u} {Y : Type v} [TopologicalSpace X] [TopologicalSpace Y] {x₀ : X} {y₀ : Y}

/-- The identity of `π₁(Y, y₀)` fixes every class: `1 · [f] = [f]`.
Catalogue: ht-def-action-of-pi-1-y-on-x-y. -/
theorem one_smul (f : BasedMap x₀ y₀) : SMulRel 1 f f :=
  one_self fun x hx => by rw [Set.mem_singleton_iff.1 hx]; exact f.2

/-- The left-action law `(α * β) · [f] = α · (β · [f])` in the field's product. In Lean it fails for the
right action `[f] · α` (our literal reading of May–Ponto's `h₁` in the field's order).
Catalogue: ht-def-action-of-pi-1-y-on-x-y. -/
theorem mul_smul {α β : FundamentalGroup.Concat Y y₀} {f g k : BasedMap x₀ y₀}
    (h₁ : SMulRel β f g) (h₂ : SMulRel α g k) : SMulRel (α * β) f k :=
  trans h₂ h₁

/-- Classes in the same orbit are freely homotopic.
Catalogue: ht-def-action-of-pi-1-y-on-x-y. -/
theorem homotopic {α : FundamentalGroup.Concat Y y₀} {f g : BasedMap x₀ y₀}
    (h : SMulRel α f g) : f.1.Homotopic g.1 := by
  obtain ⟨H, -⟩ := h
  exact ⟨H.symm⟩

/-- Dictionary with the print: `α · [f] = [g]` iff some homotopy starting at `f` and ending at
`g` has the basepoint trace a loop of class `α⁻¹`, i.e. May–Ponto's `[a][f] = [h₁]` is
`(mk a)⁻¹ · [f]` here. Fails for the right action and for a track read as `α⁻¹`.
Catalogue: ht-def-action-of-pi-1-y-on-x-y. -/
theorem iff_homotopy_inv (α : FundamentalGroup.Concat Y y₀) (f g : BasedMap x₀ y₀) :
    SMulRel α f g ↔
      ∃ (h : f.1.Homotopy g.1) (a : Path y₀ y₀),
        FundamentalGroup.Concat.mk a = α⁻¹ ∧ ∀ t : unitInterval, h (t, x₀) = a t := by
  constructor
  · rintro ⟨H, a, rfl, hH⟩
    exact ⟨H.symm, a.symm, rfl, fun t => hH (unitInterval.symm t) x₀ rfl⟩
  · rintro ⟨h, a, ha, hh⟩
    refine ⟨h.symm, a.symm, ?_, fun t x hx => ?_⟩
    · rw [← FundamentalGroup.Concat.inv_mk, ha, inv_inv]
    · rw [Set.mem_singleton_iff.1 hx]
      exact hh (unitInterval.symm t)

/-- Dictionary with the print in May's group: under the isomorphism `α ↦ (unop α)⁻¹` from
`FundamentalGroup.Concat` to Mathlib's `FundamentalGroup` (May's product, first `f`, then `g`
is `[g][f]`), `α · [f] = [g]` is the printed `[β][f] = [h₁]`: a homotopy from `f` to `g` along
which the basepoint traces a loop of class `β`, the image of `α`.
Catalogue: ht-def-action-of-pi-1-y-on-x-y. -/
theorem iff_may (α : FundamentalGroup.Concat Y y₀) (f g : BasedMap x₀ y₀) :
    SMulRel α f g ↔
      ∃ (h : f.1.Homotopy g.1) (a : Path y₀ y₀),
        FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk a) =
          (MulEquiv.inv' (FundamentalGroup Y y₀)).symm α ∧
        ∀ t : unitInterval, h (t, x₀) = a t := by
  rw [iff_homotopy_inv]
  refine exists_congr fun h => exists_congr fun a => and_congr_left fun _ => ?_
  exact ⟨fun ha => congrArg MulOpposite.unop ha, fun ha => congrArg MulOpposite.op ha⟩

/-- May's product of loop classes ([93, p. 6]: `[g][f] = [g · f]`, first `f`, then `g`) is
Mathlib's product on `FundamentalGroup`. -/
theorem may_mul (p q : Path y₀ y₀) :
    FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk p) *
        FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk q) =
      FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk (q.trans p)) :=
  rfl

/-- The isomorphism `α ↦ (unop α)⁻¹` sends the class of `a` to May's class of `a` reversed. -/
theorem inv'_symm_mk (a : Path y₀ y₀) :
    (MulEquiv.inv' (FundamentalGroup Y y₀)).symm (FundamentalGroup.Concat.mk a) =
      FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk a.symm) :=
  rfl

end ContinuousMap.BasedMap.SMulRel.Sanity

namespace HomotopyGroup.SMulRel.Sanity

open ContinuousMap.HomotopicAlong.Sanity

variable {N : Type w} {Y : Type v} [TopologicalSpace Y] {y : Y}

/-- A homotopy rel `∂Iⁿ` is a homotopy along the trivial class on `∂Iⁿ`. -/
theorem homotopicAlong_one_of_homotopic {γ δ : GenLoop N Y y} (h : GenLoop.Homotopic γ δ) :
    ContinuousMap.HomotopicAlong (1 : FundamentalGroup.Concat Y y) (Cube.boundary N) γ.1 δ.1 := by
  obtain ⟨H⟩ := h
  exact ⟨H.toHomotopy, Path.refl y, rfl, fun t z hz => (H.eq_fst t hz).trans (γ.2 z hz)⟩

/-- A free homotopy of loops from `δ` to `γ` whose two ends trace the loop `a` gives
`δ · a ≃ a · γ` rel endpoints (first `δ`, then `a`). -/
theorem trans_homotopic_of_homotopy {δ γ a : Path y y}
    (H : δ.toContinuousMap.Homotopy γ.toContinuousMap)
    (h0 : ∀ t, H (t, 0) = a t) (h1 : ∀ t, H (t, 1) = a t) :
    (δ.trans a).Homotopic (a.trans γ) := by
  obtain ⟨F⟩ := Path.Homotopic.map_trans_evalAt H Path.id
  have e1 : ((Path.id.map δ.continuous).trans (H.evalAt 1)).cast δ.source.symm γ.target.symm =
      δ.trans a := by
    ext t
    simp only [Path.cast_coe, Path.trans_apply, Path.map_coe, Function.comp_apply]
    split_ifs
    · rfl
    · exact h1 _
  have e2 : ((H.evalAt 0).trans (Path.id.map γ.continuous)).cast δ.source.symm γ.target.symm =
      a.trans γ := by
    ext t
    simp only [Path.cast_coe, Path.trans_apply, Path.map_coe, Function.comp_apply]
    split_ifs
    · exact h0 _
    · rfl
  exact ⟨e1 ▸ e2 ▸ F.pathCast δ.source.symm γ.target.symm⟩

/-- The identity of `π₁(Y, y)` fixes every element of `πₙ(Y, y)`.
Catalogue: ht-def-action-of-the-fundamental-group-on-the-higher-homotopy-group. -/
theorem one_smul (c : HomotopyGroup N Y y) : SMulRel 1 c c := by
  induction c using Quotient.inductionOn with
  | h γ => exact ⟨γ, γ, rfl, rfl, one_self γ.2⟩

/-- Every `α` fixes the class of the constant map (the identity of `πₙ` for `n ≥ 1`): `π₁` acts
by automorphisms. Fails if the boundary is required to stay at `y` (a based homotopy whose track
is ignored is fine, one whose track must be `α` on all of `Iⁿ` is not).
Catalogue: ht-def-action-of-the-fundamental-group-on-the-higher-homotopy-group. -/
theorem smul_const (α : FundamentalGroup.Concat Y y) :
    SMulRel α (⟦GenLoop.const⟧ : HomotopyGroup N Y y) ⟦GenLoop.const⟧ :=
  ⟨GenLoop.const, GenLoop.const, rfl, rfl, const α _⟩

/-- The left-action law `(α * β) · c = α · (β · c)`, with the middle element given by different
representatives. Fails for the right action (homotopy from `γ` to `δ` along `α`).
Catalogue: ht-def-action-of-the-fundamental-group-on-the-higher-homotopy-group. -/
theorem mul_smul {α β : FundamentalGroup.Concat Y y} {c d e : HomotopyGroup N Y y}
    (h₁ : SMulRel β c d) (h₂ : SMulRel α d e) : SMulRel (α * β) c e := by
  obtain ⟨γ, δ, rfl, rfl, hβ⟩ := h₁
  obtain ⟨δ', ε, hδ, rfl, hα⟩ := h₂
  have h1 := homotopicAlong_one_of_homotopic (Quotient.exact hδ)
  refine ⟨γ, ε, rfl, rfl, ?_⟩
  have h := trans (trans hα h1) hβ
  rwa [mul_one] at h

/-- Dictionary with the print: `α · c = d` iff some representatives `γ` of `c` and `δ` of `d`
are joined by a homotopy from `γ` to `δ` along which `∂Iⁿ` traces a loop of class `α⁻¹`, i.e.
May–Ponto's `[a][γ] = [δ]` is `(mk a)⁻¹ · ⟦γ⟧ = ⟦δ⟧` here.
Catalogue: ht-def-action-of-the-fundamental-group-on-the-higher-homotopy-group. -/
theorem iff_homotopy_inv (α : FundamentalGroup.Concat Y y) (c d : HomotopyGroup N Y y) :
    SMulRel α c d ↔
      ∃ γ δ : GenLoop N Y y, (⟦γ⟧ : HomotopyGroup N Y y) = c ∧
        (⟦δ⟧ : HomotopyGroup N Y y) = d ∧
        ∃ (H : γ.1.Homotopy δ.1) (a : Path y y), FundamentalGroup.Concat.mk a = α⁻¹ ∧
          ∀ (t : unitInterval) (x : N → unitInterval), x ∈ Cube.boundary N → H (t, x) = a t := by
  constructor
  · rintro ⟨γ, δ, hc, hd, h⟩
    exact ⟨γ, δ, hc, hd, symm h⟩
  · rintro ⟨γ, δ, hc, hd, h⟩
    refine ⟨γ, δ, hc, hd, ?_⟩
    have h' := symm h
    rwa [inv_inv] at h'

/-- Dictionary with the print in May's group: under `α ↦ (unop α)⁻¹`, `α · c = d` is the printed
`[β][γ] = [δ]` for representatives `γ`, `δ` and a homotopy from `γ` to `δ` along which `∂Iⁿ`
traces a loop of class `β`, the image of `α`.
Catalogue: ht-def-action-of-the-fundamental-group-on-the-higher-homotopy-group. -/
theorem iff_may (α : FundamentalGroup.Concat Y y) (c d : HomotopyGroup N Y y) :
    SMulRel α c d ↔
      ∃ γ δ : GenLoop N Y y, (⟦γ⟧ : HomotopyGroup N Y y) = c ∧
        (⟦δ⟧ : HomotopyGroup N Y y) = d ∧
        ∃ (H : γ.1.Homotopy δ.1) (a : Path y y),
          FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk a) =
            (MulEquiv.inv' (FundamentalGroup Y y)).symm α ∧
          ∀ (t : unitInterval) (x : N → unitInterval), x ∈ Cube.boundary N → H (t, x) = a t := by
  rw [iff_homotopy_inv]
  refine exists_congr fun γ => exists_congr fun δ => and_congr_right fun _ =>
    and_congr_right fun _ => exists_congr fun H => exists_congr fun a =>
      and_congr_left fun _ => ?_
  exact ⟨fun ha => congrArg MulOpposite.unop ha, fun ha => congrArg MulOpposite.op ha⟩

/-- Test (May–Ponto, Definition 1.4.4: for `n = 1` the action is conjugation), with its sign:
under Mathlib's `π₁ ≃ FundamentalGroup`, read in the field's `FundamentalGroup.Concat`, `α · c = d`
forces `d = α c α⁻¹` (first `α`, then `c`, then `α` backwards). The print's `[a][c]` is the other
conjugate, `α⁻¹ c α`. Fails for the right action and for a track read as `α⁻¹`.
Catalogue: ht-def-action-of-the-fundamental-group-on-the-higher-homotopy-group. -/
theorem pi1_conj (α : FundamentalGroup.Concat Y y) (c d : HomotopyGroup (Fin 1) Y y)
    (h : SMulRel α c d) :
    MulOpposite.op (HomotopyGroup.pi1EquivFundamentalGroup d) =
      α * MulOpposite.op (HomotopyGroup.pi1EquivFundamentalGroup c) * α⁻¹ := by
  obtain ⟨γ, δ, rfl, rfl, H, a, rfl, hH⟩ := h
  let H' : (genLoopEquivOfUnique (Fin 1) δ).toContinuousMap.Homotopy
      (genLoopEquivOfUnique (Fin 1) γ).toContinuousMap :=
    { toFun := fun ts => H (ts.1, fun _ => ts.2)
      continuous_toFun := by fun_prop
      map_zero_left := fun _ => H.apply_zero _
      map_one_left := fun _ => H.apply_one _ }
  have hc := HomotopyGroup.SMulRel.Sanity.trans_homotopic_of_homotopy H'
    (fun t => hH t _ ⟨0, Or.inl rfl⟩) (fun t => hH t _ ⟨0, Or.inr rfl⟩)
  have key : FundamentalGroup.Concat.mk (genLoopEquivOfUnique (Fin 1) δ) *
      FundamentalGroup.Concat.mk a =
      FundamentalGroup.Concat.mk a *
        FundamentalGroup.Concat.mk (genLoopEquivOfUnique (Fin 1) γ) := by
    rw [FundamentalGroup.Concat.mk_mul_mk, FundamentalGroup.Concat.mk_mul_mk]
    exact congrArg (fun q => MulOpposite.op (FundamentalGroup.fromPath q)) (Quotient.sound hc)
  exact eq_mul_inv_of_mul_eq key

/-- For `n = 1` every `α` moves every `c` to some `d`: the track of a free homotopy from
`α c α⁻¹` to `c` is built from the truncations of a loop of class `α`. No hypothesis on `Y`.
Catalogue: ht-def-action-of-the-fundamental-group-on-the-higher-homotopy-group. -/
theorem pi1_exists (α : FundamentalGroup.Concat Y y) (c : HomotopyGroup (Fin 1) Y y) :
    ∃ d, SMulRel α c d := by
  obtain ⟨a, rfl⟩ := ContinuousMap.HomotopicAlong.Sanity.exists_mk α
  obtain ⟨γ0, rfl⟩ := Quotient.exists_rep c
  obtain ⟨g, hg⟩ : ∃ g : Path y y, genLoopEquivOfUnique (Fin 1) γ0 = g := ⟨_, rfl⟩
  have et : ∀ t : unitInterval, a.extend (min (t : ℝ) 1) = a t := fun t => by
    rw [min_eq_left t.2.2, Path.extend_extends']
  have e1 : a.extend (min ((1 : unitInterval) : ℝ) 1) = y := (et 1).trans a.target
  have e0 : a.extend (min ((0 : unitInterval) : ℝ) 1) = y := (et 0).trans a.source
  obtain ⟨P, hP, hP1⟩ : ∃ P : ∀ t : unitInterval, Path (a.extend (min (t : ℝ) 1)) y,
      Continuous ↿P ∧ ∀ u, P 1 u = y := by
    refine ⟨fun t => (a.truncate t 1).cast rfl a.extend_one.symm, ?_, fun u => ?_⟩
    · exact a.truncate_continuous_family.comp
        (f := fun x : unitInterval × unitInterval => ((x.1 : ℝ), (1 : ℝ), x.2)) (by fun_prop)
    · change a.extend (min (max (u : ℝ) 1) 1) = y
      rw [max_eq_right u.2.2, min_self, Path.extend_one]
  obtain ⟨L, hL, hc⟩ : ∃ L : ∀ t : unitInterval,
      Path (a.extend (min (t : ℝ) 1)) (a.extend (min (t : ℝ) 1)),
      Continuous ↿L ∧ (L 1).cast e1.symm e1.symm = ((Path.refl y).trans g).trans (Path.refl y) := by
    refine ⟨fun t => ((P t).trans g).trans (P t).symm,
      Path.trans_continuous_family _
        (Path.trans_continuous_family _ hP _ (g.continuous.comp continuous_snd)) _
        (Path.symm_continuous_family _ hP), ?_⟩
    ext u
    simp only [Path.cast_coe, Path.trans_apply, Path.symm_apply, Path.refl_apply]
    split_ifs
    · exact hP1 _
    · rfl
    · exact hP1 _
  have hL2 : Continuous fun tx : unitInterval × (Fin 1 → unitInterval) => L tx.1 (tx.2 0) :=
    hL.comp (f := fun tx : unitInterval × (Fin 1 → unitInterval) => (tx.1, tx.2 0))
      (continuous_fst.prodMk ((continuous_apply 0).comp continuous_snd))
  refine ⟨⟦(genLoopEquivOfUnique (Fin 1)).symm ((L 0).cast e0.symm e0.symm)⟧,
    (genLoopEquivOfUnique (Fin 1)).symm ((L 1).cast e1.symm e1.symm),
    (genLoopEquivOfUnique (Fin 1)).symm ((L 0).cast e0.symm e0.symm), ?_, rfl,
    { toFun := fun tx => L tx.1 (tx.2 0)
      continuous_toFun := hL2
      map_zero_left := fun _ => rfl
      map_one_left := fun _ => rfl }, a, rfl, fun t x hx => ?_⟩
  · apply HomotopyGroup.pi1EquivFundamentalGroup.injective
    show Quotient.mk _ (genLoopEquivOfUnique (Fin 1)
        ((genLoopEquivOfUnique (Fin 1)).symm ((L 1).cast e1.symm e1.symm))) =
      Quotient.mk _ (genLoopEquivOfUnique (Fin 1) γ0)
    rw [Equiv.apply_symm_apply, hc, hg]
    exact Quotient.sound ⟨(Path.Homotopy.transRefl _).trans (Path.Homotopy.reflTrans _)⟩
  · obtain ⟨i, hi | hi⟩ := hx <;> rw [Subsingleton.elim i 0] at hi <;>
      change L t (x 0) = a t <;> rw [hi, ← et t]
    · exact (L t).source
    · exact (L t).target

/-- Test (May–Ponto, Definition 1.4.4), whole: for `n = 1`, `α · c = d` iff `d = α c α⁻¹` in
the field's `FundamentalGroup.Concat`, under Mathlib's `π₁ ≃ FundamentalGroup`: the graph is the
graph of conjugation, and the print's `[a][c]` is the other conjugate, `α⁻¹ c α`.
Catalogue: ht-def-action-of-the-fundamental-group-on-the-higher-homotopy-group. -/
theorem pi1_conj_iff (α : FundamentalGroup.Concat Y y) (c d : HomotopyGroup (Fin 1) Y y) :
    SMulRel α c d ↔
      MulOpposite.op (HomotopyGroup.pi1EquivFundamentalGroup d) =
        α * MulOpposite.op (HomotopyGroup.pi1EquivFundamentalGroup c) * α⁻¹ := by
  refine ⟨HomotopyGroup.SMulRel.Sanity.pi1_conj α c d, fun h => ?_⟩
  obtain ⟨d₀, hd₀⟩ := HomotopyGroup.SMulRel.Sanity.pi1_exists α c
  have h₀ := HomotopyGroup.SMulRel.Sanity.pi1_conj α c d₀ hd₀
  have e : d = d₀ :=
    HomotopyGroup.pi1EquivFundamentalGroup.injective (MulOpposite.op_injective (h.trans h₀.symm))
  rwa [e]

end HomotopyGroup.SMulRel.Sanity

namespace groupCohomology.Sanity

/-- Test (Etingof–Gelaki–Nikshych–Ostrik, Example 1.7.2(i)): `H⁰(π; B) = Bᵖ`, the invariants,
for a `k`-linear representation `B` of `π` (a π-module for `k = ℤ`).
Catalogue: ht-not-group-cohomology. -/
theorem h0_iso_invariants {k π : Type} [CommRing k] [Group π] (B : Rep k π) :
    Nonempty (groupCohomology B 0 ≅ ModuleCat.of k B.ρ.invariants) :=
  ⟨H0Iso B⟩

end groupCohomology.Sanity

namespace HomotopyGroup.SMulRel.Sanity

open ContinuousMap.HomotopicAlong.Sanity

variable {N : Type w} {Y : Type v} [TopologicalSpace Y] {y : Y}

/-- With no coordinates the boundary of the cube is empty. -/
theorem not_mem_boundary_empty (x : Empty → unitInterval) : x ∉ Cube.boundary Empty := by
  rintro ⟨i, -⟩
  exact i.elim

/-- For representatives `γ` of `c` and `δ` of `d`, `α · c = d` iff `δ` is homotopic to `γ` along
`α` on `∂Iⁿ`: any pair of representatives serves. No homotopy extension is used: homotopies rel
`∂Iⁿ` are homotopies along the trivial class, and they compose with the given one.
Catalogue: ht-def-action-of-the-fundamental-group-on-the-higher-homotopy-group. -/
theorem mk_iff_homotopicAlong (α : FundamentalGroup.Concat Y y) (γ δ : GenLoop N Y y) :
    SMulRel α (⟦γ⟧ : HomotopyGroup N Y y) ⟦δ⟧ ↔
      ContinuousMap.HomotopicAlong α (Cube.boundary N) δ.1 γ.1 := by
  constructor
  · rintro ⟨γ', δ', hγ, hδ, h⟩
    have h1 := homotopicAlong_one_of_homotopic (Quotient.exact hδ.symm)
    have h2 := homotopicAlong_one_of_homotopic (Quotient.exact hγ)
    have h3 := trans (trans h1 h) h2
    rwa [one_mul, mul_one] at h3
  · exact fun h => ⟨γ, δ, rfl, rfl, h⟩

/-- Degenerate edge `N = ∅` (`π₀`, no boundary): every `α` relates `c` to `d` iff `c = d`, so
`π₁` acts trivially on `π₀`, as on May–Ponto's based `[S⁰, Y]`. Fails if the track is pinned on
all of `Iⁿ`: then a class whose representatives miss the path component of `y` relates to nothing.
Catalogue: ht-def-action-of-the-fundamental-group-on-the-higher-homotopy-group. -/
theorem empty_iff (α : FundamentalGroup.Concat Y y) (c d : HomotopyGroup Empty Y y) :
    SMulRel α c d ↔ c = d := by
  constructor
  · rintro ⟨γ, δ, rfl, rfl, H, -, -, -⟩
    have H' : Nonempty (ContinuousMap.HomotopyRel δ.1 γ.1 (Cube.boundary Empty)) :=
      ⟨{ toHomotopy := H, prop' := fun t x hx => absurd hx (not_mem_boundary_empty x) }⟩
    exact (Quotient.sound H').symm
  · rintro rfl
    induction c using Quotient.inductionOn with
    | h γ =>
      obtain ⟨a, rfl⟩ := exists_mk α
      exact ⟨γ, γ, rfl, rfl, ContinuousMap.Homotopy.refl γ.1, a, rfl,
        fun t x hx => absurd hx (not_mem_boundary_empty x)⟩

end HomotopyGroup.SMulRel.Sanity
