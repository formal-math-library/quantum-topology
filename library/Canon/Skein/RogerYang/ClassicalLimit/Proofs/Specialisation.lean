/-
The classical limit as the quotient of the skein algebra by `s - 1`, with its bracket.
-/
import Canon.RingTheory.Poisson.DeformationQuantization
import Canon.Lemmas.Skein.RogerYang.ClassicalLimit.Specialisation
import Mathlib.Algebra.MonoidAlgebra.MapDomain
import Mathlib.RingTheory.Ideal.Maps

/-!
# The quotient of the skein algebra is the classical limit

Let `f : R →+* R₁` be onto with kernel the multiples of `t`, sending `s` to `1` and the punctures
to the punctures, and let `A` be the skein algebra over `R`.  Then a commutative quotient `C'` of
`A` by `t A` is `Skein.RogerYang.ClassicalLimit` over `R₁`, with a bracket read off the commutators
of `A`.

## Main result

* `Skein.RogerYang.exists_classicalLimit_of_quotient`.
* `Skein.RogerYang.mapRingHom_surjective_and_dvd`: the hypothesis for group rings.
-/

open scoped Manifold ContDiff

noncomputable section

namespace Skein.RogerYang

universe u

variable {Sbar : Type u} [TopologicalSpace Sbar] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) Sbar]
  [IsManifold (𝓡 2) ∞ Sbar] [T2Space Sbar] {o : Manifold.Orientation (𝓡 2) Sbar} {V : Set Sbar}
  {R R₁ : Type*} [CommRing R] [CommRing R₁] {s : Rˣ} {u : V → Rˣ} {u₁ : V → R₁ˣ}
  {A : Type*} [Ring A] [Algebra R A] {C' : Type*} [CommRing C'] [Algebra R C']

/-- A commutative quotient of the skein algebra by `t` is the classical limit, and its bracket read
off commutators makes the classical limit a Poisson algebra. -/
theorem exists_classicalLimit_of_quotient (f : R →+* R₁) (hf : Function.Surjective f)
    (hs : f s = 1) (hu : ∀ v, f (u v) = u₁ v) {t : R} (ht : f t = 0)
    (hker : ∀ r, f r = 0 → t ∣ r) (e : SkeinModule o R s u ≃ₗ[R] A)
    (hmul : ∀ α β : Link V, e (SkeinModule.mk o R s u (α.stack β)) =
      e (SkeinModule.mk o R s u α) * e (SkeinModule.mk o R s u β))
    (hone : e (SkeinModule.mk o R s u (Link.empty V)) = 1)
    (π : A →ₐ[R] C') (B : PoissonAlgebra R C') (hπ : Function.Surjective π)
    (hπk : ∀ a, π a = 0 ↔ ∃ b, a = t • b)
    (hB : ∀ a b z, a * b - b * a = t • z → B.bracket (π a) (π b) = π z) :
    ∃ hc : ∀ a b : ClassicalLimit o R₁ u₁, a * b = b * a,
    letI : CommRing (ClassicalLimit o R₁ u₁) :=
      { (inferInstance : Ring (ClassicalLimit o R₁ u₁)) with mul_comm := hc }
    ∃ (σ : C' ≃+* ClassicalLimit o R₁ u₁) (π₁ : A →+* ClassicalLimit o R₁ u₁)
      (B₁ : PoissonAlgebra R₁ (ClassicalLimit o R₁ u₁)),
      (∀ L, π₁ (e (SkeinModule.mk o R s u L)) = ClassicalLimit.mk o R₁ u₁ L) ∧
      Function.Surjective π₁ ∧ (∀ a, π₁ a = 0 ↔ ∃ b, a = t • b) ∧
      (∀ r, π₁ (algebraMap R A r) = algebraMap R₁ (ClassicalLimit o R₁ u₁) (f r)) ∧
      (∀ a b z, a * b - b * a = t • z → B₁.bracket (π₁ a) (π₁ b) = π₁ z) ∧
      (∀ a, σ (π a) = π₁ a) ∧
      (∀ r, σ (algebraMap R C' r) = algebraMap R₁ (ClassicalLimit o R₁ u₁) (f r)) ∧
      ∀ a b, σ (B.bracket a b) = B₁.bracket (σ a) (σ b) := by
  obtain ⟨g, hgs, hgsmul, hgL, hgk⟩ := ClassicalLimit.exists_specialisation o R₁ u₁ f hf s u hs hu
  have hind : ∀ {motive : A → Prop}, (∀ (L : Link V) (r : R), motive (r • e (SkeinModule.mk o R s u L))) →
      motive 0 → (∀ a b, motive a → motive b → motive (a + b)) → ∀ a, motive a := by
    intro motive hmk h0 hadd a
    obtain ⟨x, rfl⟩ := e.surjective a
    obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective _ x
    induction y using Finsupp.induction_linear with
    | zero => rw [Submodule.Quotient.mk_zero]; exact e.map_zero.symm ▸ h0
    | add y z hy hz => rw [Submodule.Quotient.mk_add]; exact (e.map_add _ _).symm ▸ hadd _ _ hy hz
    | single q r =>
      induction q using Quot.ind with | _ L =>
      have h1 : (Finsupp.single (LinkClass.mk L) r : LinkClass V →₀ R) =
          r • Finsupp.single (LinkClass.mk L) 1 := by simp
      show motive (e (Submodule.Quotient.mk (Finsupp.single (LinkClass.mk L) r)))
      rw [h1, Submodule.Quotient.mk_smul]
      exact (e.map_smul r _).symm ▸ hmk L r
  let p₀ : A →+ ClassicalLimit o R₁ u₁ := g.comp e.symm.toAddMonoidHom
  have hp₀L : ∀ (r : R) L, p₀ (r • e (SkeinModule.mk o R s u L)) =
      f r • ClassicalLimit.mk o R₁ u₁ L := fun r L => by
    show g (e.symm _) = _
    rw [map_smul, e.symm_apply_apply, hgsmul, hgL]
  have hp₀1 : p₀ 1 = 1 := by
    rw [← hone, ← one_smul R (e _), hp₀L, map_one, one_smul, ClassicalLimit.mk_empty]
  have hp₀mul : ∀ a b, p₀ (a * b) = p₀ a * p₀ b := by
    intro a
    refine hind (motive := fun a => ∀ b, p₀ (a * b) = p₀ a * p₀ b) (fun L r => ?_)
      (fun b => by simp) (fun a a' ha ha' b => by
        rw [add_mul, map_add, map_add, add_mul, ha, ha']) a
    refine hind (fun L' r' => ?_) (by simp) fun b b' hb hb' => by
      rw [mul_add, map_add, map_add, mul_add, hb, hb']
    rw [smul_mul_smul_comm, ← hmul, hp₀L, hp₀L, hp₀L, ClassicalLimit.mk_stack, map_mul,
      smul_mul_smul_comm]
  let p : A →+* ClassicalLimit o R₁ u₁ :=
    { toFun := p₀
      map_one' := hp₀1
      map_mul' := hp₀mul
      map_zero' := map_zero p₀
      map_add' := map_add p₀ }
  have hpsurj : Function.Surjective p := fun c => by
    obtain ⟨x, rfl⟩ := hgs c
    exact ⟨e x, congrArg g (e.symm_apply_apply x)⟩
  have hpk : ∀ a, p a = 0 ↔ ∃ b, a = t • b := fun a => by
    refine ⟨fun h => ?_, ?_⟩
    · have h1 : ∃ y, e.symm a = t • y := by
        refine Submodule.smul_induction_on ((hgk _).1 h) (fun r hr x _ => ?_) fun x y hx hy => ?_
        · obtain ⟨r', rfl⟩ := hker r hr
          exact ⟨r' • x, mul_smul t r' x⟩
        · obtain ⟨x', rfl⟩ := hx
          obtain ⟨y', rfl⟩ := hy
          exact ⟨x' + y', (smul_add t x' y').symm⟩
      obtain ⟨y, hy⟩ := h1
      exact ⟨e y, by rw [← map_smul, ← hy, e.apply_symm_apply]⟩
    · rintro ⟨b, rfl⟩
      show g (e.symm (t • b)) = 0
      rw [map_smul, hgsmul, ht, zero_smul]
  have hpalg : ∀ r, p (algebraMap R A r) = algebraMap R₁ (ClassicalLimit o R₁ u₁) (f r) :=
    fun r => by
    rw [Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one, ← hone,
      ← ClassicalLimit.mk_empty o R₁ u₁]
    exact hp₀L r _
  have hkk : RingHom.ker π.toRingHom = RingHom.ker p := Ideal.ext fun a =>
    (hπk a).trans (hpk a).symm
  let σ₀ : C' →+* ClassicalLimit o R₁ u₁ :=
    π.toRingHom.liftOfSurjective hπ ⟨p, hkk.le⟩
  have hσ₀ : ∀ a, σ₀ (π a) = p a := fun a =>
    RingHom.liftOfSurjective_comp_apply π.toRingHom hπ ⟨p, hkk.le⟩ a
  have hbij : Function.Bijective σ₀ := by
    refine ⟨(injective_iff_map_eq_zero σ₀).2 fun c hc => ?_, fun c => ?_⟩
    · obtain ⟨a, rfl⟩ := hπ c
      exact (hπk a).2 ((hpk a).1 ((hσ₀ a).symm.trans hc))
    · obtain ⟨a, rfl⟩ := hpsurj c
      exact ⟨π a, hσ₀ a⟩
  let σ : C' ≃+* ClassicalLimit o R₁ u₁ := RingEquiv.ofBijective σ₀ hbij
  have hσalg : ∀ r, σ (algebraMap R C' r) = algebraMap R₁ (ClassicalLimit o R₁ u₁) (f r) :=
    fun r => by rw [← π.commutes]; exact (hσ₀ _).trans (hpalg r)
  have hc : ∀ a b : ClassicalLimit o R₁ u₁, a * b = b * a := fun a b => by
    obtain ⟨a, rfl⟩ := σ.surjective a
    obtain ⟨b, rfl⟩ := σ.surjective b
    rw [← map_mul, ← map_mul, mul_comm]
  refine ⟨hc, ?_⟩
  let _ : CommRing (ClassicalLimit o R₁ u₁) :=
    { (inferInstance : Ring (ClassicalLimit o R₁ u₁)) with mul_comm := hc }
  have hsymm : ∀ (r : R) (x : ClassicalLimit o R₁ u₁),
      σ.symm (f r • x) = r • σ.symm x := fun r x => σ.injective <| by
    rw [σ.apply_symm_apply, Algebra.smul_def r, map_mul, hσalg, σ.apply_symm_apply,
      Algebra.smul_def]
  have hσsmul : ∀ (r : R) (x : C'), σ (r • x) = f r • σ x := fun r x => σ.symm.injective <| by
    rw [hsymm, σ.symm_apply_apply, σ.symm_apply_apply]
  let br := LinearMap.mk₂ R₁
    (fun x y : ClassicalLimit o R₁ u₁ => σ (B.bracket (σ.symm x) (σ.symm y)))
    (fun x x' y => by rw [map_add, map_add, LinearMap.add_apply, map_add])
    (fun r x y => by
      obtain ⟨r, rfl⟩ := hf r
      rw [hsymm, map_smul, LinearMap.smul_apply, hσsmul])
    (fun x y y' => by rw [map_add, map_add, map_add])
    (fun r x y => by
      obtain ⟨r, rfl⟩ := hf r
      rw [hsymm, map_smul, hσsmul])
  have hbr : ∀ x y, br x y = σ (B.bracket (σ.symm x) (σ.symm y)) := fun _ _ => rfl
  refine ⟨σ, p,
    { bracket := br
      bracket_self := fun a => by rw [hbr, B.bracket_self, map_zero]
      jacobi := fun a b c => by
        simp only [hbr, σ.symm_apply_apply]
        rw [B.jacobi, map_add]
      leibniz := fun a b c => by
        simp only [hbr]
        rw [map_mul, B.leibniz, map_add, map_mul, map_mul, σ.apply_symm_apply,
          σ.apply_symm_apply] },
    fun L => ?_, hpsurj, hpk, hpalg, fun a b z hz => ?_, hσ₀, hσalg, fun a b => ?_⟩
  · have h := hp₀L 1 L
    rwa [one_smul, map_one, one_smul] at h
  · show br (p a) (p b) = p z
    rw [hbr, ← hσ₀ a, ← hσ₀ b, ← hσ₀ z]
    show σ (B.bracket (σ.symm (σ (π a))) (σ.symm (σ (π b)))) = σ (π z)
    rw [σ.symm_apply_apply, σ.symm_apply_apply, hB a b z hz]
  · show σ (B.bracket a b) = br (σ a) (σ b)
    rw [hbr, σ.symm_apply_apply, σ.symm_apply_apply]

/-- Changing the coefficients of a group ring along a surjection with kernel the multiples of `t`
is onto with kernel the multiples of `t`. -/
theorem mapRingHom_surjective_and_dvd {S T G : Type*} [CommRing S] [CommRing T] [AddCommMonoid G]
    (g : S →+* T) (hg : Function.Surjective g) {t : S} (hk : ∀ a, g a = 0 → t ∣ a) :
    Function.Surjective (AddMonoidAlgebra.mapRingHom G g) ∧
      ∀ r : AddMonoidAlgebra S G, AddMonoidAlgebra.mapRingHom G g r = 0 →
        AddMonoidAlgebra.single 0 t ∣ r := by
  refine ⟨fun x => ?_, fun r hr => ?_⟩
  · induction x using AddMonoidAlgebra.induction_linear with
    | zero => exact ⟨0, map_zero _⟩
    | add x y hx hy =>
      obtain ⟨a, rfl⟩ := hx
      obtain ⟨b, rfl⟩ := hy
      exact ⟨a + b, map_add _ _ _⟩
    | single m c =>
      obtain ⟨c, rfl⟩ := hg c
      exact ⟨AddMonoidAlgebra.single m c, AddMonoidAlgebra.mapRingHom_single g m c⟩
  · rw [← AddMonoidAlgebra.sum_coeff_single r]
    refine Finset.dvd_sum fun m _ => ?_
    obtain ⟨c, hc⟩ := hk (r.coeff m) (by
      simpa using congrArg (fun x : AddMonoidAlgebra T G => x.coeff m) hr)
    exact ⟨AddMonoidAlgebra.single m c, by rw [AddMonoidAlgebra.single_mul_single, zero_add, ← hc]⟩

end Skein.RogerYang
