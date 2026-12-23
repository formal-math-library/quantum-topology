/-
The p-DG nilHecke algebras categorify the positive half of small quantum sl₂: the proof.
-/
import Canon.Lemmas.NilHecke.SmallPlus.BlockHom
import Canon.Lemmas.NilHecke.SmallPlus.Categorification
import Canon.Lemmas.NilHecke.SmallPlus.Data
import Canon.Lemmas.NilHecke.SmallPlus.DotSquare
import Canon.Lemmas.NilHecke.SmallPlus.Flip
import Canon.Lemmas.NilHecke.SmallPlus.Generators
import Canon.Lemmas.NilHecke.SmallPlus.TwistIso
import Canon.Lemmas.NilHecke.SmallPlus.TwistedBialgebraIso
import Canon.Lemmas.NilHecke.SmallPlus.Cyclotomic
import Canon.Lemmas.PDG.InductionAdjunction
import Canon.RingTheory.NilHecke.PDG.Categorification.Statements

/-!
# The p-DG nilHecke algebras categorify `u⁺_O(sl₂)`: proof

In fewer than `p` strands the balanced polynomials reduce `NH_n`, and pairs of them `NH_n ⊗ NH_m`,
to the ground field, and from `p` strands on the derived categories vanish
(`PDG.exists_categorification`). The sign `a = -1` is the sign `a = 1` read through the flip of
the strands.
-/

open CategoryTheory PDG
open scoped TensorProduct DirectSum

namespace NilHecke

universe u

/-- Into the p-DG nilHecke algebras a left adjoint of restriction is the induction. -/
theorem isInduction_dotSquare_of_adjunction {k : Type u} [Field k] {p : ℕ} [Fact p.Prime]
    [CharP k p] (hgen : ∀ r, r < p → HasBalancedGenerator k p r) {n m : ℕ}
    (ι : AlgHom (Alg.tensor (dotSquareAlg k p n) (dotSquareAlg k p m)) (dotSquareAlg k p (n + m)))
    {F : DerivedCategory (Alg.tensor (dotSquareAlg k p n) (dotSquareAlg k p m)) ⥤
      DerivedCategory (dotSquareAlg k p (n + m))} (adj : F ⊣ restrictDerived ι) :
    IsInduction ι F := by
  rcases lt_or_ge (n + m) p with h | h
  · obtain ⟨D, G, -, hG, hc, -⟩ := (hgen n (by omega)).box (hgen m (by omega))
    exact G.isInduction_of_adjunction (Ground.bijective_algebraMap k p 2) hG hc adj
  · obtain ⟨b, hb, hb1⟩ := exists_dotSquareD_eq_one k p (n + m) h
    exact isInduction_of_isZero ι (isZero_of_d_eq_one hb hb1) F

/-- **p-DG nilHecke algebras categorify small quantum `sl₂`** (Khovanov–Qi).

Route: the book's proof is its subsections on pp. 46–56. What it cites is done by these lemmas.
* `NH_n` for `n < p` is quasi-isomorphic to a matrix algebra, `P⁺_n` is a compact generator and
  `K₀` is free of rank one: `NilHecke.exists_balancedFrame`, `NilHecke.HasBalancedGenerator`,
  `PDG.MatrixFrame.Generator.isMorita`, `PDG.Mod.IsMorita.bijective_smul`. Departure: instead
  of the map to the matrix algebra and `Sym_n ≃ k`, tensoring with `P⁺_n` is shown to be an
  equivalence from the derived category of `k`.
* `NH_n` is contractible for `n ≥ p`: `NilHecke.exists_dotSquareD_eq_one`,
  `PDG.GrothendieckGroup.subsingleton_of_d_eq_one`.
* The external product is an isomorphism on `K₀`: `PDG.Mod.IsMorita.exists_boxEquiv`,
  `NilHecke.HasBalancedGenerator.isMorita_box`, `PDG.exists_boxEquiv_of_d_eq_one`.
* Induction on classes: departure, restriction is computed as tensoring with a complex of class
  the quantum binomial (`NilHecke.HasBalancedGenerator.exists_restrict`) and induction is its
  adjoint, tensoring with the dual complex (`PDG.Mod.exists_leftAdjoint_of_iso_derivedTensor`).
  The adjoint is the derived tensor product `A ⊗^L_B -`: the modules `P⁺_n ⊠ P⁺_m ⊗ V` are
  orthogonal to quasi-isomorphisms and resolve every module, and from `p` strands on the derived
  category vanishes (`NilHecke.isInduction_dotSquare_of_adjunction`).
* The twisted restriction takes `P⁺_{n+m}` to `(P⁺_n ⊠ P⁺_m){-nm}` and compact objects to
  compact ones: `NilHecke.isTwist_blockHom`, `NilHecke.nonempty_twistedRestrict_iso_box`,
  `NilHecke.HasBalancedGenerator.exists_twistedRestrict`. Departure: it is derived by resolving
  with the Morita equivalence, not by cofibrance of the bimodule.
* The quantum integers below `p` are units and the divided powers multiply and comultiply by the
  displayed constants: `NilHecke.SmallPlus.isUnit_symInt`,
  `SmallQuantumPlus.dividedPower_mul_dividedPower`, `SmallQuantumPlus.comul_dividedPower`.
* `Φ`, a linear isomorphism by `SmallQuantumPlus.exists_linearEquiv_family`, is one of twisted
  bialgebras: departure, the book's direct computation on functors is replaced by
  `SmallQuantumPlus.comul_dividedPower_mul_dividedPower` in `u⁺_O`, which makes `u⁺_O` a twisted
  bialgebra
  (`SmallQuantumPlus.exists_gradedAlgebra_isTwistedBialgebra`), carried back along `Φ`
  (`PDG.exists_isTwistedBialgebraIso_of_categorification`).
* The symmetry between `a = 1` and `a = -1`: `NilHecke.strandFlip`,
  `NilHecke.strandDerivation_strandFlip_crossing`, `NilHecke.rename_rev_weight`. -/
theorem pdg_nilHecke_categorifies_smallQuantumPlus_proved (k : Type u) [Field k] (p : ℕ)
    [Fact p.Prime] [CharP k p] (a : k) (α : (n : ℕ) → Fin n → k)
    (β : (n m : ℕ) → Fin (n + m) → k)
    (h : (a = 1 ∧ (∀ n (i : Fin n), α n i = ((i : ℕ) : k) + 1 - (n : k)) ∧
          ∀ n m (i : Fin (n + m)), β n m i = if (i : ℕ) < n then (m : k) else 0) ∨
        (a = -1 ∧ (∀ n (i : Fin n), α n i = -((i : ℕ) : k)) ∧
          ∀ n m (i : Fin (n + m)), β n m i = if (i : ℕ) < n then 0 else (n : k))) :
    ∃ (A : ℕ → Alg k p 2) (φ : ∀ n, StrandAlgebra k n ≃ₐ[k] (A n).carrier),
      (∀ n, IsNilHeckePDG a (A n) (φ n)) ∧
      ∃ (ι : ∀ n m, AlgHom (Alg.tensor (A n) (A m)) (A (n + m)))
        (hι : ∀ n m, IsTwist (ι n m)
          (φ (n + m) (∑ i, β n m i • dot k i)))
        (P : ∀ n, Mod (A n)) (hP : ∀ n, n < p → IsCompact.{u} (toDerived (P n)))
        (e : ∀ n, (P n).carrier ≃ₗ[k] MvPolynomial (Fin n) k),
        (∀ n m, IsJuxtaposition (φ n) (φ m) (φ (n + m)) (ι n m)) ∧
        (∀ n, IsPolynomialModule (φ n) (α n) (P n) (e n)) ∧
        ∃ (_ : ∀ n, _root_.Module (SmallQuantumRing p) (GrothendieckGroup (A n)))
          (_ : ∀ n m,
            _root_.Module (SmallQuantumRing p) (GrothendieckGroup (Alg.tensor (A n) (A m)))),
          (∀ n (M : Mod (A n)) (hM : IsCompact.{u} (toDerived M)),
            ∃ hM' : IsCompact.{u} (toDerived (M.shift 1)),
              (SmallQuantumRing.q p : SmallQuantumRing p) • GrothendieckGroup.of (toDerived M) hM =
                GrothendieckGroup.of (toDerived (M.shift 1)) hM') ∧
          (∀ n m (M : Mod (Alg.tensor (A n) (A m))) (hM : IsCompact.{u} (toDerived M)),
            ∃ hM' : IsCompact.{u} (toDerived (M.shift 1)),
              (SmallQuantumRing.q p : SmallQuantumRing p) • GrothendieckGroup.of (toDerived M) hM =
                GrothendieckGroup.of (toDerived (M.shift 1)) hM') ∧
          ∃ (Φ : (⨁ n, GrothendieckGroup (A n)) ≃ₗ[SmallQuantumRing p] SmallQuantumPlus p)
            (box : ∀ n m,
              GrothendieckGroup (A n) ⊗[SmallQuantumRing p] GrothendieckGroup (A m)
                ≃ₗ[SmallQuantumRing p] GrothendieckGroup (Alg.tensor (A n) (A m)))
            (ind : ∀ n m, GrothendieckGroup (A n) →ₗ[SmallQuantumRing p]
              GrothendieckGroup (A m) →ₗ[SmallQuantumRing p] GrothendieckGroup (A (n + m)))
            (res : ∀ n m, GrothendieckGroup (A (n + m)) →ₗ[SmallQuantumRing p]
              GrothendieckGroup (A n) ⊗[SmallQuantumRing p] GrothendieckGroup (A m)),
            (∃ _ : GradedAlgebra fun n =>
                Submodule.span (SmallQuantumRing p) {SmallQuantumPlus.dividedPower p n},
              IsTwistedBialgebraIso (SmallQuantumRing.q p ^ 2)
                ((AddMonoidHom.mul (R := ℕ)).compr₂ (Nat.castAddMonoidHom ℤ))
                (fun n => Submodule.span (SmallQuantumRing p) {SmallQuantumPlus.dividedPower p n})
                (SmallQuantumPlus.comul p)
                (GrothendieckGroup.of (toDerived (P 0)) (hP 0 (Fact.out : p.Prime).pos))
                ind res Φ) ∧
            (∀ r s, r < p → s < p →
              SmallQuantumPlus.comul p
                  (SmallQuantumPlus.dividedPower p r * SmallQuantumPlus.dividedPower p s) =
                ∑ i ∈ Finset.antidiagonal r, ∑ j ∈ Finset.antidiagonal s,
                  ((SmallQuantumRing.q p ^ (-((i.1 * i.2 + j.1 * j.2 + 2 * i.2 * j.1 : ℕ) : ℤ)) :
                      (SmallQuantumRing p)ˣ) : SmallQuantumRing p) •
                    ((SmallQuantumPlus.dividedPower p i.1 * SmallQuantumPlus.dividedPower p j.1)
                      ⊗ₜ[SmallQuantumRing p]
                        (SmallQuantumPlus.dividedPower p i.2 *
                          SmallQuantumPlus.dividedPower p j.2))) ∧
            (∀ n (hn : n < p), Function.Bijective fun r : SmallQuantumRing p =>
              r • GrothendieckGroup.of (toDerived (P n)) (hP n hn)) ∧
            (∀ n, p ≤ n → Subsingleton (GrothendieckGroup (A n))) ∧
            (∀ n (hn : n < p),
              Φ (DirectSum.lof (SmallQuantumRing p) ℕ (fun r => GrothendieckGroup (A r)) n
                  (GrothendieckGroup.of (toDerived (P n)) (hP n hn))) =
                SmallQuantumPlus.dividedPower p n) ∧
            ∀ n m,
              (∀ (M : Mod (A n)) (hM : IsCompact.{u} (toDerived M)) (N : Mod (A m))
                  (hN : IsCompact.{u} (toDerived N)),
                ∃ hMN : IsCompact.{u} (toDerived (M.box N)),
                  box n m (GrothendieckGroup.of (toDerived M) hM ⊗ₜ[SmallQuantumRing p]
                      GrothendieckGroup.of (toDerived N) hN) =
                    GrothendieckGroup.of (toDerived (M.box N)) hMN) ∧
              (∃ (Ind : DerivedCategory (Alg.tensor (A n) (A m)) ⥤ DerivedCategory (A (n + m)))
                  (_ : IsInduction (ι n m) Ind)
                  (hInd : ∀ X, IsCompact.{u} X → IsCompact.{u} (Ind.obj X)),
                ∀ (M : Mod (A n)) (hM : IsCompact.{u} (toDerived M)) (N : Mod (A m))
                  (hN : IsCompact.{u} (toDerived N))
                  (hMN : IsCompact.{u} (toDerived (M.box N))),
                  ind n m (GrothendieckGroup.of (toDerived M) hM)
                      (GrothendieckGroup.of (toDerived N) hN) =
                    GrothendieckGroup.of (Ind.obj (toDerived (M.box N))) (hInd _ hMN)) ∧
              ∃ (XRes : DerivedCategory (A (n + m)) ⥤ DerivedCategory (Alg.tensor (A n) (A m)))
                  (hXRes : ∀ X, IsCompact.{u} X → IsCompact.{u} (XRes.obj X)),
                IsDerivedTwistedRestriction (ι n m) (hι n m) XRes ∧
                (n + m < p → Nonempty (XRes.obj (toDerived (P (n + m))) ≅
                  toDerived (((P n).box (P m)).shift (-((n * m : ℕ) : ℤ))))) ∧
                ∀ (M : Mod (A (n + m))) (hM : IsCompact.{u} (toDerived M)),
                  box n m (res n m (GrothendieckGroup.of (toDerived M) hM)) =
                    GrothendieckGroup.of (XRes.obj (toDerived M)) (hXRes _ hM) := by
  have hgen : ∀ n, n < p → HasBalancedGenerator k p n := fun n hn =>
    exists_balancedFrame k p (SmallQuantumRing.q p) hn
  rcases h with ⟨rfl, hα, hβ⟩ | ⟨rfl, hα, hβ⟩
  · have hblock : ∀ n m, ∃ (ι : AlgHom (Alg.tensor (dotSquareAlg k p n) (dotSquareAlg k p m))
        (dotSquareAlg k p (n + m))) (hι : IsTwist ι (∑ i, β n m i • dot k i)),
        (∀ a b, ι.toNonUnitalAlgHom (a ⊗ₜ[k] b) = strandShift k n (n + m) 0 (by omega) a *
          strandShift k m (n + m) n le_rfl b) ∧
        (n + m < p → Nonempty ((balancedPoly k p (n + m)).twistedRestrict ι _ hι ≅
          ((balancedPoly k p n).box (balancedPoly k p m)).shift (-((n * m : ℕ) : ℤ)))) :=
      fun n m => by
      obtain ⟨ι, hι⟩ := exists_blockHom (k := k) (p := p) (n := n) (m := m) (N := n + m)
        (o := 0)
        (o' := n) (by omega) le_rfl (.inl (by omega))
      have hc : ∑ i, β n m i • dot k i =
          ∑ i : Fin (n + m), (if (i : ℕ) < n then (m : k) else 0) • dot k i :=
        Finset.sum_congr rfl fun i _ => by rw [hβ]
      refine ⟨ι, hc ▸ isTwist_blockHom k p hι (.inl (by omega)) (.inr le_rfl) m, hι,
        fun _ => ?_⟩
      exact nonempty_twistedRestrict_iso_box_left ι hι (hc.trans (sum_ite_smul_dot _ m)) _
    choose ι hι hval htw using hblock
    obtain ⟨i₁, i₂, h₁, h₂, Φ, box, hfree, hzero, hΦ, hrest⟩ := exists_categorification
      (fun n => dotSquareAlg k p n) (Ground.bijective_algebraMap k p 2)
      (fun n => balancedPoly k p n) (fun n hn => (hgen n hn).isMorita)
      (fun n m hn hm => (hgen n hn).isMorita_box (hgen m hm))
      (fun n hn => exists_dotSquareD_eq_one k p n hn) ι _ hι
      (fun n m h =>
        have : Fact ((ι n m).toNonUnitalAlgHom 1 = 1) := ⟨(hι n m).map_one⟩
        (hgen n (by omega)).exists_restrict (hgen m (by omega)) (hgen _ h) (ι n m))
      (fun n m h => (hgen _ h).exists_twistedRestrict (ι n m) (hι n m) (htw n m h))
    have hA : ∀ n, IsNilHeckePDG (1 : k) (dotSquareAlg k p n) AlgEquiv.refl := fun n =>
      ⟨fun d => (Submodule.map_id _).symm, dotSquareD_dot,
        fun j => strandDerivation_crossing_one dotSquareD_crossing j⟩
    refine ⟨fun n => dotSquareAlg k p n, fun n => AlgEquiv.refl, hA,
      ι, hι, fun n => balancedPoly k p n,
      fun n hn => (hgen n hn).isMorita.isCompact (Ground.bijective_algebraMap k p 2),
      fun n => LinearEquiv.refl k _,
      fun n m => ⟨⟨1, hA n, hA m, hA (n + m)⟩, ?_, ?_, ?_, ?_, (hι n m).map_one⟩,
      fun n => ⟨fun i v => ?_, fun j v => strandRepHom_crossing j v, fun v => ?_,
        fun d v => balancedPoly_grading_iff k n d v⟩,
      i₁, i₂, h₁, h₂, Φ, box, SmallQuantumPlus.pullMul p Φ, SmallQuantumPlus.pullComul p Φ,
      exists_isTwistedBialgebraIso_of_categorification _ _ Φ _ hfree hzero hΦ,
      fun _ _ hr hs => SmallQuantumPlus.comul_dividedPower_mul_dividedPower p hr hs, hfree, hzero,
      hΦ,
      fun n m =>
        let ⟨hb, ⟨Ind, adj, hInd, hIndΦ⟩, hX⟩ := hrest n m
        ⟨hb, ⟨Ind, isInduction_dotSquare_of_adjunction hgen (ι n m) adj, hInd,
          fun M hM N hN hMN => (congrArg (fun y => DirectSum.component (SmallQuantumRing p) ℕ
            (fun r => GrothendieckGroup (dotSquareAlg k p r)) (n + m) (Φ.symm y))
              (hIndΦ M hM N hN hMN).symm).trans (by
            rw [Φ.symm_apply_apply, DirectSum.component.lof_self])⟩, hX⟩⟩
    · intro i
      refine (hval n m (dot k i) 1).trans ?_
      rw [map_one, mul_one, strandShift_dot]
      exact congrArg (dot k) (Fin.ext (Nat.zero_add _))
    · intro j j' hj
      refine (hval n m (crossing k j) 1).trans ?_
      rw [map_one, mul_one, strandShift_crossing]
      exact congrArg (crossing k) (Fin.ext ((Nat.zero_add _).trans hj.symm))
    · intro i
      refine (hval n m 1 (dot k i)).trans ?_
      rw [map_one, one_mul, strandShift_dot]
      exact congrArg (dot k) (Fin.ext rfl)
    · intro j j' hj
      refine (hval n m 1 (crossing k j)).trans ?_
      rw [map_one, one_mul, strandShift_crossing]
      exact congrArg (crossing k) (Fin.ext hj.symm)
    · exact LinearMap.congr_fun (strandRepHom_dot i) v
    · simp only [hα]
      rfl
  · have hblock : ∀ n m, ∃ (ι : AlgHom (Alg.tensor (dotSquareAlg k p n) (dotSquareAlg k p m))
        (dotSquareAlg k p (n + m)))
        (hι : IsTwist ι (strandFlip k (n + m) (∑ i, β n m i • dot k i))),
        (∀ a b, ι.toNonUnitalAlgHom (a ⊗ₜ[k] b) = strandShift k n (n + m) m (by omega) a *
          strandShift k m (n + m) 0 (by omega) b) ∧
        (n + m < p → Nonempty ((balancedPoly k p (n + m)).twistedRestrict ι _ hι ≅
          ((balancedPoly k p n).box (balancedPoly k p m)).shift (-((n * m : ℕ) : ℤ)))) :=
      fun n m => by
      obtain ⟨ι, hι⟩ := exists_blockHom (k := k) (p := p) (n := n) (m := m) (N := n + m)
        (o := m)
        (o' := 0) (by omega) (by omega) (.inr (by omega))
      have hc : strandFlip k (n + m) (∑ i, β n m i • dot k i) =
          ∑ i : Fin (n + m), (if (i : ℕ) < m then (n : k) else 0) • dot k i := by
        rw [map_sum]
        refine Fintype.sum_equiv Fin.revPerm _ _ fun i => ?_
        rw [map_smul, strandFlip_dot, hβ, Fin.revPerm_apply, Fin.val_rev]
        congr 1
        split_ifs <;> first | rfl | omega
      refine ⟨ι, hc ▸ isTwist_blockHom k p hι (.inr le_rfl) (.inl (by omega)) n, hι,
        fun _ => ?_⟩
      exact nonempty_twistedRestrict_iso_box_right ι hι (hc.trans (sum_ite_smul_dot _ n)) _
    choose ι hι hval htw using hblock
    obtain ⟨i₁, i₂, h₁, h₂, Φ, box, hfree, hzero, hΦ, hrest⟩ := exists_categorification
      (fun n => dotSquareAlg k p n) (Ground.bijective_algebraMap k p 2)
      (fun n => balancedPoly k p n) (fun n hn => (hgen n hn).isMorita)
      (fun n m hn hm => (hgen n hn).isMorita_box (hgen m hm))
      (fun n hn => exists_dotSquareD_eq_one k p n hn) ι _ hι
      (fun n m h =>
        have : Fact ((ι n m).toNonUnitalAlgHom 1 = 1) := ⟨(hι n m).map_one⟩
        (hgen n (by omega)).exists_restrict (hgen m (by omega)) (hgen _ h) (ι n m))
      (fun n m h => (hgen _ h).exists_twistedRestrict (ι n m) (hι n m) (htw n m h))
    have hA : ∀ n, IsNilHeckePDG (-1 : k) (dotSquareAlg k p n) (strandFlip k n) := fun n =>
      ⟨fun d => (map_strandFlip_strandGrading k n d).symm,
        strandDerivation_strandFlip_dot dotSquareD_dot,
        strandDerivation_strandFlip_crossing dotSquareD_crossing⟩
    refine ⟨fun n => dotSquareAlg k p n, fun n => strandFlip k n, hA,
      ι, hι, fun n => balancedPoly k p n,
      fun n hn => (hgen n hn).isMorita.isCompact (Ground.bijective_algebraMap k p 2),
      fun n => (MvPolynomial.renameEquiv k Fin.revPerm).toLinearEquiv,
      fun n m => ⟨⟨-1, hA n, hA m, hA (n + m)⟩, ?_, ?_, ?_, ?_, (hι n m).map_one⟩,
      fun n => ⟨fun i v => ?_, fun j v => ?_, fun v => ?_, fun d v => ?_⟩,
      i₁, i₂, h₁, h₂, Φ, box, SmallQuantumPlus.pullMul p Φ, SmallQuantumPlus.pullComul p Φ,
      exists_isTwistedBialgebraIso_of_categorification _ _ Φ _ hfree hzero hΦ,
      fun _ _ hr hs => SmallQuantumPlus.comul_dividedPower_mul_dividedPower p hr hs, hfree, hzero,
      hΦ,
      fun n m =>
        let ⟨hb, ⟨Ind, adj, hInd, hIndΦ⟩, hX⟩ := hrest n m
        ⟨hb, ⟨Ind, isInduction_dotSquare_of_adjunction hgen (ι n m) adj, hInd,
          fun M hM N hN hMN => (congrArg (fun y => DirectSum.component (SmallQuantumRing p) ℕ
            (fun r => GrothendieckGroup (dotSquareAlg k p r)) (n + m) (Φ.symm y))
              (hIndΦ M hM N hN hMN).symm).trans (by
            rw [Φ.symm_apply_apply, DirectSum.component.lof_self])⟩, hX⟩⟩
    · intro i
      refine (congrArg (fun a => (ι n m).toNonUnitalAlgHom (a ⊗ₜ[k] 1))
        (strandFlip_dot k i)).trans ?_
      refine (hval n m _ _).trans ?_
      rw [map_one, mul_one, strandShift_dot, strandFlip_dot]
      refine congrArg (dot k) (Fin.ext ?_)
      simp only [blockStrand, Fin.val_rev, Fin.val_castAdd]
      omega
    · intro j j' hj
      refine (congrArg (fun a => (ι n m).toNonUnitalAlgHom (a ⊗ₜ[k] 1))
        (strandFlip_crossing k j)).trans ?_
      refine (hval n m _ _).trans ?_
      rw [map_one, mul_one, map_neg, strandShift_crossing, strandFlip_crossing]
      refine congrArg (fun c => -crossing k c) (Fin.ext ?_)
      simp only [blockCrossing, Fin.val_rev, hj]
      omega
    · intro i
      refine (congrArg (fun a => (ι n m).toNonUnitalAlgHom (1 ⊗ₜ[k] a))
        (strandFlip_dot k i)).trans ?_
      refine (hval n m _ _).trans ?_
      rw [map_one, one_mul, strandShift_dot, strandFlip_dot]
      refine congrArg (dot k) (Fin.ext ?_)
      simp only [blockStrand, Fin.val_rev, Fin.val_natAdd]
      omega
    · intro j j' hj
      refine (congrArg (fun a => (ι n m).toNonUnitalAlgHom (1 ⊗ₜ[k] a))
        (strandFlip_crossing k j)).trans ?_
      refine (hval n m _ _).trans ?_
      rw [map_one, one_mul, map_neg, strandShift_crossing, strandFlip_crossing]
      refine congrArg (fun c => -crossing k c) (Fin.ext ?_)
      simp only [blockCrossing, Fin.val_rev, hj]
      omega
    · change MvPolynomial.rename Fin.rev (strandRepHom k n (strandFlip k n (dot k i)) v) =
        MvPolynomial.X i * MvPolynomial.rename Fin.rev v
      rw [rename_rev_strandRep_strandFlip strandRepHom_dot strandRepHom_crossing, strandRepHom_dot]
      rfl
    · change (MvPolynomial.X (leftStrand j) - MvPolynomial.X (rightStrand j)) *
          MvPolynomial.rename Fin.rev (strandRepHom k n (strandFlip k n (crossing k j)) v) =
        MvPolynomial.rename Fin.rev v - MvPolynomial.rename
          (Equiv.swap (leftStrand j) (rightStrand j)) (MvPolynomial.rename Fin.rev v)
      rw [rename_rev_strandRep_strandFlip strandRepHom_dot strandRepHom_crossing]
      exact strandRepHom_crossing j _
    · simp only [hα]
      change MvPolynomial.rename Fin.rev (balancedD k n v) =
        MvPolynomial.mkDerivation k (fun i => MvPolynomial.X i ^ 2)
            (MvPolynomial.rename Fin.rev v) +
          (∑ i : Fin n, MvPolynomial.C (-((i : ℕ) : k)) * MvPolynomial.X i) *
            MvPolynomial.rename Fin.rev v
      rw [← rename_rev_mkDerivation, ← rename_rev_weight, ← map_mul, ← map_add]
      rfl
    · exact (balancedPoly_grading_iff k n d v).trans
        (forall_mem_support_rename_rev (fun s => 2 * s - (n.choose 2 : ℤ) = d) v).symm

end NilHecke
