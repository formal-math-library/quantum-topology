/-
The connectivity theorem of the conjugacy problem from the toolkit of a marked surface.
-/
import Canon.Lemmas.NormalSurfaces.Conjugacy.Sweep.Joined
import Canon.Surface.ConjugacyProblem.Proofs.Decider.Correct
import Canon.Surface.ConjugacyProblem.Proofs.Model.Curves

/-!
# Chains of states

A tuple of automorphisms with an invariant multicurve is a system of curves of a marked surface.
An automorphism which carries it to short data is, inverted, a second state of this system, and
the chain which joins the two states is a chain of short steps through short conjugates.

## Main definitions

* `NormalSurfaces.Conjugacy.chainBound`: the bound of the chains.

## Main results

* `NormalSurfaces.Conjugacy.connectBound_chainBound`: the connectivity theorem from toolkits.
* `NormalSurfaces.Conjugacy.computable_chainBound`: the bound is computable.
-/

noncomputable section

open Relation
open Canon.CharacterVariety.CharacterRigidity (SurfaceGroup)

namespace NormalSurfaces.Conjugacy

variable {G : ℕ}

/-- The bound of the chains, from the number and the bound of the toolkit of each genus. -/
def chainBound (H : ℕ → ℕ) (f : ℕ → ℕ → ℕ) (G N : ℕ) : ℕ :=
  (f G)^[18 * (H G + 1)] (N + H G + 4)

/-- Joined states give a chain of short steps through short conjugates. -/
theorem hasShortChain_of_joined {M : MarkedSurface G} (F₀ : Finset M.Curve) {r k L : ℕ}
    {φ : Fin r → MulAut (SurfaceGroup G)} {C : Fin k → SurfaceGroup G} {C' : Finset M.Curve}
    (hC : ∀ j, ∃ c ∈ C', c.1 = elementClass (C j))
    (h1 : (M.curveData F₀).IsState φ L C' 1) {a : MulAut (SurfaceGroup G)}
    (h : (M.curveData F₀).Joined φ L C' 1 a) : HasShortChain L a⁻¹ φ C := by
  have hgood : ∀ {b}, (M.curveData F₀).IsState φ L C' b →
      (∀ i, IsSmallOuter L (b⁻¹ * φ i * b⁻¹⁻¹)) ∧ ∀ j, IsSmallClass L (b⁻¹ (C j)) := by
    intro b hb
    refine ⟨fun i => by rw [inv_inv, mul_assoc]; exact hb.1 i, fun j => ?_⟩
    obtain ⟨c, hc, he⟩ := hC j
    refine classLength_le_iff_isSmallClass.1 ?_
    rw [← smul_elementClass, ← he]
    exact hb.2 c hc
  suffices key : ∃ n, ∃ η : Fin (n + 1) → MulAut (SurfaceGroup G), η 0 = 1 ∧
      η (Fin.last n) = a⁻¹ ∧ (∀ m : Fin n, IsSmallOuter L (η m.succ * (η m.castSucc)⁻¹)) ∧
      ∀ m, (∀ i, IsSmallOuter L (η m * φ i * (η m)⁻¹)) ∧ ∀ j, IsSmallClass L (η m (C j)) by
    obtain ⟨n, η, h0, hlast, hrest⟩ := key
    exact ⟨n, η, h0, hlast ▸ SameOuter.refl _, hrest⟩
  induction h with
  | refl =>
    refine ⟨0, fun _ => 1, rfl, inv_one.symm, fun m => m.elim0, fun _ => ?_⟩
    simpa using hgood h1
  | @tail x y _ hxy ih =>
    obtain ⟨n, η, h0, hlast, hstep, hsmall⟩ := ih
    refine ⟨n + 1, Fin.snoc η y⁻¹, ?_, Fin.snoc_last (α := fun _ => MulAut (SurfaceGroup G)) _ _,
      fun m => ?_, fun m => ?_⟩
    · rw [← Fin.castSucc_zero, Fin.snoc_castSucc]
      exact h0
    · induction m using Fin.lastCases with
      | last =>
        rw [Fin.succ_last, Fin.snoc_last, Fin.snoc_castSucc, hlast, inv_inv]
        have := (show IsSmallOuter L (x⁻¹ * y) from hxy.2.2).inv
        rwa [mul_inv_rev, inv_inv] at this
      | cast i =>
        rw [← Fin.castSucc_succ, Fin.snoc_castSucc, Fin.snoc_castSucc]
        exact hstep i
    · induction m using Fin.lastCases with
      | last =>
        rw [Fin.snoc_last]
        exact hgood hxy.2.1
      | cast i =>
        rw [Fin.snoc_castSucc]
        exact hsmall i

/-- **The connectivity theorem from toolkits.** -/
theorem connectBound_chainBound {H : ℕ → ℕ} {f : ℕ → ℕ → ℕ}
    (hkit : ∀ G (M : MarkedSurface G), ∃ F₀ : Finset M.Curve,
      ∃ T : Toolkit (MulAut (SurfaceGroup G)) M.Curve (H G) (f G),
        T.toCurveData = M.curveData F₀) :
    ConnectBound (chainBound H f) := by
  classical
  intro G hG N r k φ C θ hr hinv hφ hC hθ hθC
  obtain ⟨⟨S, _, _, _, _, x, e, c, hS, hrep, hne, hpair⟩, hperm⟩ := hinv
  let M : MarkedSurface G := ⟨S, x, e, hS, hG⟩
  obtain ⟨F₀, T, hT⟩ := hkit G M
  have hcar : ∀ j, M.Carries (c j) (elementClass (C j)) := fun j =>
    ⟨C j, hne j, rfl, hrep j⟩
  let cl : Fin k → M.Curve := fun j => ⟨elementClass (C j), c j, hcar j⟩
  set C' : Finset M.Curve := Finset.univ.image cl with hC'
  have hsys : (M.curveData F₀).IsSystem φ C' := by
    refine ⟨fun a ha b hb => ?_, fun i a ha => ?_⟩
    · obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 ha
      obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 hb
      rcases eq_or_ne i j with rfl | hij
      · exact M.inter_self _
      · have hd : (c i).range ∩ (c j).range = ∅ := (hpair hij).1.inter_eq
        refine Nat.le_zero.1 ((MarkedSurface.inter_le_ncard (hcar i) (hcar j)
          (hd ▸ Set.finite_empty)).trans ?_)
        simp [hd]
    · obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 ha
      obtain ⟨j', z, h⟩ := hperm i j
      refine Finset.mem_image.2 ⟨j', Finset.mem_univ _, Subtype.ext ?_⟩
      show elementClass (C j') = elementClass (φ i (C j))
      rcases h with h | h <;> rw [h, elementClass_conj]
      rw [elementClass_inv]
  have hmem : ∀ j, ∃ c ∈ C', c.1 = elementClass (C j) := fun j =>
    ⟨cl j, Finset.mem_image_of_mem _ (Finset.mem_univ _), rfl⟩
  set N' := N + H G + 4 with hN'
  have hN : N ≤ N' := by omega
  have hstate : ∀ η : MulAut (SurfaceGroup G), (∀ i, IsSmallOuter N (η * φ i * η⁻¹)) →
      (∀ j, IsSmallClass N (η (C j))) → (M.curveData F₀).IsState φ N' C' η⁻¹ := by
    refine fun η h1 h2 => ⟨fun i => ?_, fun a ha => ?_⟩
    · show IsSmallOuter N' (η⁻¹⁻¹ * (φ i * η⁻¹))
      rw [inv_inv, ← mul_assoc]
      exact (h1 i).mono hN
    · obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 ha
      show classLength (η⁻¹⁻¹ • elementClass (C j)) ≤ N'
      rw [inv_inv, smul_elementClass]
      exact (classLength_le_iff_isSmallClass.2 (h2 j)).trans hN
  have h1 : (M.curveData F₀).IsState φ N' C' 1 := by
    simpa using hstate 1 (fun i => by simpa using hφ i) (fun j => by simpa using hC j)
  have hb := hstate θ hθ hθC
  rw [← hT] at hsys h1 hb
  have hJ := T.joined (H G) hsys (Nat.le_add_left _ _) (by omega) (by omega) (by omega) h1 hb
  have hmono := T.isState_mono h1 (T.le_iterate (18 * (H G + 1)) N')
  rw [hT] at hJ hmono
  show HasShortChain ((f G)^[18 * (H G + 1)] N') θ φ C
  simpa using hasShortChain_of_joined F₀ hmem hmono hJ

/-- The bound of the chains is computable. -/
theorem computable_chainBound {H : ℕ → ℕ} {f : ℕ → ℕ → ℕ} (hH : Computable H)
    (hf : Computable₂ f) : Computable₂ (chainBound H f) := by
  have hstart : Computable fun p : ℕ × ℕ => p.2 + H p.1 + 4 :=
    Primrec.nat_add.to_comp.comp (Primrec.nat_add.to_comp.comp Computable.snd
      (hH.comp Computable.fst)) (Computable.const 4)
  have hsteps : Computable fun p : ℕ × ℕ => 18 * (H p.1 + 1) :=
    Primrec.nat_mul.to_comp.comp (Computable.const 18)
      (Computable.succ.comp (hH.comp Computable.fst))
  refine (Computable.nat_rec hsteps hstart (h := fun p q => f p.1 q.2)
    (hf.comp (Computable.fst.comp Computable.fst)
      (Computable.snd.comp Computable.snd)).to₂).of_eq fun p => ?_
  obtain ⟨G, N⟩ := p
  simp only [chainBound]
  generalize 18 * (H G + 1) = n
  induction n with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply', ← ih]

end NormalSurfaces.Conjugacy

end
