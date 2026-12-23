import Canon.Other.Proofs.Lemmas.Topology.SingularHomology.TwistedCap
import Mathlib.Data.Quot

/-!
# Twists from integral cocycles

An integral one-cocycle `φ` and a unit `u` give the twist `σ ↦ u ^ φ σ`. As the boundaries of the
integral chains form a free group, every homomorphism on one-cycles that vanishes on boundaries is
the restriction of a cocycle.
-/

noncomputable section

open Finsupp

namespace Canon.EdgeTwist

variable {X : Type} [TopologicalSpace X] {R : Type} [CommRing R]

/-- An integral cocycle is additive along each singular triangle. -/
lemma cocycle_face_one {φ : SingularSimplex X 1 → ℤ}
    (hφ : (EdgeTwist.trivial X ℤ).coboundary 1 φ = 0) (σ : SingularSimplex X 2) :
    φ (σ.face 1) = φ (σ.face 2) + φ (σ.face 0) := by
  have h := congrFun hφ σ
  rw [trivial_coboundary_one, Pi.zero_apply] at h
  linarith

/-- The twist `σ ↦ u ^ φ σ` of an integral cocycle and a unit. -/
def ofCocycle (u : Rˣ) (φ : SingularSimplex X 1 → ℤ)
    (hφ : (EdgeTwist.trivial X ℤ).coboundary 1 φ = 0) : EdgeTwist X R where
  val σ := u ^ φ σ
  val_face_one σ := by rw [cocycle_face_one hφ, zpow_add]

/-- A homomorphism on integral one-cycles that vanishes on boundaries extends to a cocycle. -/
theorem exists_cocycle_extending
    (g : LinearMap.ker ((EdgeTwist.trivial X ℤ).boundary 0) →ₗ[ℤ] ℤ)
    (hg : ∀ c, g ⟨(EdgeTwist.trivial X ℤ).boundary 1 c,
      LinearMap.mem_ker.2 ((EdgeTwist.trivial X ℤ).boundary_boundary c)⟩ = 0) :
    ∃ φ : SingularSimplex X 1 → ℤ, (EdgeTwist.trivial X ℤ).coboundary 1 φ = 0 ∧
      ∀ z : LinearMap.ker ((EdgeTwist.trivial X ℤ).boundary 0),
        Finsupp.linearCombination ℤ φ (z : TwistedChains X ℤ 1) = g z := by
  let d := (EdgeTwist.trivial X ℤ).boundary 0
  let S : Setoid (SingularSimplex X 0) :=
    { r := fun x y ↦ single x (1 : ℤ) - single y 1 ∈ LinearMap.range d
      iseqv :=
        { refl := fun x ↦ by simp
          symm := fun {x y} h ↦ by simpa using neg_mem h
          trans := fun {x y z} h h' ↦ by simpa using add_mem h h' } }
  let base : SingularSimplex X 0 → SingularSimplex X 0 := fun x ↦ (Quotient.mk S x).out
  have hrel : ∀ x, single x (1 : ℤ) - single (base x) 1 ∈ LinearMap.range d := fun x ↦
    S.iseqv.symm (Quotient.mk_out x)
  choose P hP using hrel
  let s : TwistedChains X ℤ 0 →ₗ[ℤ] TwistedChains X ℤ 1 := linearCombination ℤ P
  have hone : ∀ {n} (σ : SingularSimplex X n) p, (EdgeTwist.trivial X ℤ).height σ p = 1 :=
    fun _ _ ↦ rfl
  have hedge : ∀ σ : SingularSimplex X 1,
      d (single σ 1) = single (σ.face 0) 1 - single (σ.face 1) 1 := fun σ ↦ by
    simp [d, boundary, Fin.sum_univ_two, hone, sub_eq_add_neg]
  have hds : ∀ c, d (s (d c)) = d c := by
    intro c
    induction c using Finsupp.induction_linear with
    | zero => simp
    | add x y hx hy => simp only [map_add, hx, hy]
    | single σ a =>
      have hb : base (σ.face 0) = base (σ.face 1) :=
        congrArg Quotient.out (Quotient.sound (show single (σ.face 0) (1 : ℤ) - single (σ.face 1) 1
          ∈ LinearMap.range d from ⟨single σ 1, hedge σ⟩))
      rw [← smul_single_one σ a, map_smul, map_smul, map_smul, hedge]
      simp only [s, map_sub, linearCombination_single, one_smul, hP, hb]
      congr 1
      abel
  have hmem : ∀ c : TwistedChains X ℤ 1,
      ((LinearMap.id : TwistedChains X ℤ 1 →ₗ[ℤ] TwistedChains X ℤ 1) - s ∘ₗ d) c ∈
        LinearMap.ker d := fun c ↦ by
    simp [hds, sub_self]
  let G : TwistedChains X ℤ 1 →ₗ[ℤ] ℤ :=
    g ∘ₗ LinearMap.codRestrict (LinearMap.ker d)
      ((LinearMap.id : TwistedChains X ℤ 1 →ₗ[ℤ] TwistedChains X ℤ 1) - s ∘ₗ d) hmem
  have hG : ∀ c, linearCombination ℤ (fun σ ↦ G (single σ 1)) c = G c := fun c ↦ by
    induction c using Finsupp.induction_linear with
    | zero => simp
    | add x y hx hy => simp only [map_add, hx, hy]
    | single σ a => rw [← smul_single_one σ a, map_smul, linearCombination_single, one_smul,
        map_smul]
  refine ⟨fun σ ↦ G (single σ 1), funext fun τ ↦ ?_, fun z ↦ ?_⟩
  · show linearCombination ℤ (fun σ ↦ G (single σ 1)) _ = 0
    rw [hG, ← hg (single τ 1)]
    refine congrArg g (Subtype.ext ?_)
    simp [d, boundary_boundary]
  · rw [hG]
    refine congrArg g (Subtype.ext ?_)
    simp [d, LinearMap.mem_ker.1 z.2]

/-- When the integral one-cycles are the multiples of one of infinite order, up to boundaries,
there is a cocycle of value one on it, and the cycles of value zero bound. -/
theorem exists_cocycle_of_generator {z₁ : TwistedChains X ℤ 1}
    (hz₁ : (EdgeTwist.trivial X ℤ).boundary 0 z₁ = 0)
    (hgen : ∀ z, (EdgeTwist.trivial X ℤ).boundary 0 z = 0 →
      ∃ (n : ℤ) (w : TwistedChains X ℤ 2), n • z₁ + (EdgeTwist.trivial X ℤ).boundary 1 w = z)
    (hfree : ∀ (n : ℤ) (w : TwistedChains X ℤ 2),
      (EdgeTwist.trivial X ℤ).boundary 1 w = n • z₁ → n = 0) :
    ∃ φ : SingularSimplex X 1 → ℤ, (EdgeTwist.trivial X ℤ).coboundary 1 φ = 0 ∧
      linearCombination ℤ φ z₁ = 1 ∧
      ∀ z, (EdgeTwist.trivial X ℤ).boundary 0 z = 0 → linearCombination ℤ φ z = 0 →
        ∃ w, (EdgeTwist.trivial X ℤ).boundary 1 w = z := by
  let d := (EdgeTwist.trivial X ℤ).boundary 1
  choose deg w hw using fun z : LinearMap.ker ((EdgeTwist.trivial X ℤ).boundary 0) ↦
    hgen z (LinearMap.mem_ker.1 z.2)
  have huniq : ∀ z (n : ℤ) (v : TwistedChains X ℤ 2), n • z₁ + d v = z.1 → deg z = n :=
    fun z n v hv ↦ sub_eq_zero.1 <| hfree (deg z - n) (v - w z) <| by
      rw [map_sub, sub_smul, sub_eq_sub_iff_add_eq_add, add_comm _ (n • z₁)]
      exact hv.trans (hw z).symm
  let g : LinearMap.ker ((EdgeTwist.trivial X ℤ).boundary 0) →ₗ[ℤ] ℤ :=
    { toFun := deg
      map_add' := fun x y ↦ huniq _ _ (w x + w y) (by
        rw [map_add, add_smul, add_add_add_comm]; exact congrArg₂ (· + ·) (hw x) (hw y))
      map_smul' := fun a x ↦ huniq _ _ (a • w x) (by
        rw [map_smul, RingHom.id_apply, smul_eq_mul, mul_smul, ← smul_add]
        exact congrArg (a • ·) (hw x)) }
  obtain ⟨φ, hφ, hφg⟩ := exists_cocycle_extending g fun c ↦ huniq _ 0 c (by simp [d])
  refine ⟨φ, hφ, ?_, fun z hz hz0 ↦ ⟨w ⟨z, LinearMap.mem_ker.2 hz⟩, ?_⟩⟩
  · rw [hφg ⟨z₁, LinearMap.mem_ker.2 hz₁⟩]
    exact huniq _ 1 0 (by simp)
  · have h := hw ⟨z, LinearMap.mem_ker.2 hz⟩
    rwa [show deg ⟨z, LinearMap.mem_ker.2 hz⟩ = 0 from
      (hφg ⟨z, LinearMap.mem_ker.2 hz⟩).symm.trans hz0, zero_smul, zero_add] at h

end Canon.EdgeTwist
