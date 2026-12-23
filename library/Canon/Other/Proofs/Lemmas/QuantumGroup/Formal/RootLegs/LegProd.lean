import Canon.Other.Proofs.Lemmas.QuantumGroup.Formal.CoreAxioms.Upsilon
import Canon.Other.Proofs.Lemmas.QuantumGroup.Formal.RootLegs.Beads
import Canon.Other.Proofs.Lemmas.QuantumGroup.Formal.RootLegs.LegTensor

/-!
# Products over the legs of the completed tensor powers of `U_√ℏ`

The tensor over the legs of a family of elements of `U_√ℏ` is a homomorphism in the family, and
placing legs, merging and acting act on it leg by leg.

## Main definitions

* `Canon.FormalQuantumGroup.legProd`: the tensor over the legs, as a homomorphism.

## Main statements

* `Canon.FormalQuantumGroup.rootPlace_legProd`, `rootMerge_legProd`: placing and merging.
* `Canon.FormalQuantumGroup.legAction_legProd`: acting on `1` by separate legs.
-/

open Function PowerSeries Canon.LegMerge

noncomputable section

namespace Canon.FormalQuantumGroup

variable {k : Type*} [CommRing k] [Algebra ℚ k] {I : Type*} {a : I → I → ℤ} {d : I → kˣ}
  {m n : ℕ}

variable (a d n) in
/-- The tensor over the legs `legTensor`, as a homomorphism of monoids in the family. -/
def legProd : (Fin n → RootPower a d 1) →* RootPower a d n where
  toFun := legTensor a d n
  map_one' := by
    rw [legTensor_apply]
    exact List.prod_eq_one fun y hy ↦ by
      obtain ⟨i, rfl⟩ := List.mem_ofFn.1 hy
      exact map_one _
  map_mul' x y := (legTensor_mul x y).symm

theorem legProd_apply (x : Fin n → RootPower a d 1) :
    legProd a d n x = (List.ofFn fun i ↦ rootPlace a d (singleLeg i) (x i)).prod :=
  legTensor_apply x

/-- A family on one leg gives its element there. -/
theorem legProd_mulSingle (i : Fin n) (y : RootPower a d 1) :
    legProd a d n (Pi.mulSingle i y) = rootPlace a d (singleLeg i) y := by
  have e : (fun l ↦ rootPlace a d (singleLeg l)
        ((Pi.mulSingle i y : Fin n → RootPower a d 1) l)) =
      Pi.mulSingle i (rootPlace a d (singleLeg i) y) :=
    funext fun l ↦ by rcases eq_or_ne l i with rfl | hl <;> simp [*]
  rw [legProd_apply, e, FiniteType.EnvelopingPower.prod_ofFn_mulSingle]

/-- Homomorphisms out of the families agree if they agree on the families on one leg. -/
theorem monoidHom_ext_mulSingle {G B : Type*} [Monoid G] [Monoid B]
    (f g : (Fin m → G) →* B) (h : ∀ i y, f (Pi.mulSingle i y) = g (Pi.mulSingle i y)) : f = g :=
  MonoidHom.ext fun x ↦ by
    have e : x = (List.ofFn fun i ↦ (Pi.mulSingle i (x i) : Fin m → G)).prod := funext fun j ↦ by
      rw [Pi.list_prod_apply, List.map_ofFn]
      have : ((fun z : Fin m → G ↦ z j) ∘ fun i ↦ Pi.mulSingle i (x i)) = Pi.mulSingle j (x j) :=
        funext fun i ↦ by rcases eq_or_ne i j with rfl | hi <;> simp [*]
      rw [this, FiniteType.EnvelopingPower.prod_ofFn_mulSingle]
    rw [e, map_list_prod, map_list_prod, List.map_ofFn, List.map_ofFn]
    exact congrArg List.prod (congrArg List.ofFn (funext fun i ↦ h i (x i)))

/-- The product lies on the legs where the family is not `1`. -/
theorem legProd_mem_legSupp {S : Finset (Fin n)} {x : Fin n → RootPower a d 1}
    (hx : ∀ i ∉ S, x i = 1) : legProd a d n x ∈ legSupp a d S := by
  rw [legProd_apply]
  refine list_prod_mem fun z hz ↦ ?_
  obtain ⟨i, rfl⟩ := List.mem_ofFn.1 hz
  by_cases hi : i ∈ S
  · exact legSupp_mono (fun z hz ↦ by
      obtain ⟨_, -, rfl⟩ := Finset.mem_image.1 hz
      exact hi) (rootPlace_mem_legSupp _ _)
  · rw [hx i hi, map_one]
    exact one_mem _

/-- Linear maps that agree on the products over the legs agree. -/
theorem linearMap_ext_legProd {F G : RootPower a d n →ₗ[PowerSeries k] RootPower a d m}
    (h : ∀ x, F (legProd a d n x) = G (legProd a d n x)) : F = G :=
  linearMap_ext_legs h

/-- Placing moves the family. -/
theorem rootPlace_legProd (σ : Fin m ↪ Fin n) (x : Fin m → RootPower a d 1) :
    rootPlace a d σ (legProd a d m x) = legProd a d n (extend σ x 1) := by
  refine DFunLike.congr_fun (monoidHom_ext_mulSingle
    ((rootPlace a d σ : RootPower a d m →* RootPower a d n).comp (legProd a d m))
    ((legProd a d n).comp (Function.ExtendByOne.hom (RootPower a d 1) σ)) fun i y ↦ ?_) x
  rw [MonoidHom.comp_apply, MonoidHom.comp_apply, legProd_mulSingle]
  have e : Function.ExtendByOne.hom (RootPower a d 1) σ (Pi.mulSingle i y) =
      Pi.mulSingle (σ i) y := funext fun l ↦ by
    change extend σ (Pi.mulSingle i y) 1 l = _
    by_cases hl : ∃ j, σ j = l
    · obtain ⟨j, rfl⟩ := hl
      rw [σ.injective.extend_apply]
      rcases eq_or_ne j i with rfl | hj <;> simp [*]
    · rw [extend_apply' _ _ _ hl, Pi.one_apply, Pi.mulSingle_eq_of_ne]
      exact fun e ↦ hl ⟨i, e.symm⟩
  rw [e, legProd_mulSingle]
  exact rootPlace_rootPlace _ _ _

/-- Merging multiplies the entry behind into the one in front. -/
theorem rootMerge_legProd {p q : Fin n} (hpq : p ≠ q) (x : Fin n → RootPower a d 1) :
    rootMerge a d p q (legProd a d n x) = legProd a d n (mergeFactors p q x) := by
  set z := update x q 1 with hz
  have e : x = z * Pi.mulSingle q (x q) := funext fun i ↦ by
    rcases eq_or_ne i q with rfl | hi <;> simp [z, *]
  have hq : legProd a d n z ∈ legSupp a d (Finset.univ.erase q) :=
    legProd_mem_legSupp fun i hi ↦ by
      obtain rfl : i = q := by simpa using hi
      simp [z]
  have h₁ := rootMerge_mul_left 1 hpq hq (by simp)
  rw [rootMerge_one, mul_one] at h₁
  have hm : rootMerge a d p q (rootPlace a d (singleLeg q) (x q)) =
      rootPlace a d (singleLeg p) (x q) :=
    rootMerge_rootPlace hpq _ _ (fun _ ↦ hpq.symm) (fun _ ↦ by simp [singleLeg]) _
  have h₂ : mergeFactors p q x = z * Pi.mulSingle p (x q) := funext fun i ↦ by
    rw [mergeFactors_apply]
    rcases eq_or_ne i q with rfl | hi
    · simp [z, hpq.symm]
    · rcases eq_or_ne i p with hi' | hi'
      · subst hi'
        simp [z, hi]
      · simp [z, hi, hi']
  conv_lhs => rw [e, map_mul, legProd_mulSingle]
  rw [rootMerge_mul_right _ hpq (legSupp_mono (fun _ hz ↦ hz) (rootPlace_mem_legSupp _ _))
    (by simp [hpq, singleLeg]), h₁, hm, h₂, map_mul, legProd_mulSingle]

section Action

variable [Fintype I] [DecidableEq I] {D : CartanDatum I} {w : List I}
  (h : IsStandardData D d w) (side : Fin n → Bool)

/-- Acting on `1` leg by leg: the antipode in the right legs. -/
theorem legAction_legProd {hinj} (x : Fin n → RootPower D.a d 1) :
    legAction h (σ := id) (side := side) hinj (legProd D.a d n x) 1 =
      legProd D.a d n fun i ↦ if side i then rootAntipode h (x i) else x i := by
  have key : ∀ L : List (Fin n), L.Nodup →
      legAction h (σ := id) (side := side) hinj
          (L.map fun i ↦ rootPlace D.a d (singleLeg i) (x i)).prod 1 =
        legProd D.a d n fun i ↦ if i ∈ L then (if side i then rootAntipode h (x i) else x i)
          else 1 := by
    intro L hL
    induction L with
    | nil => simp [← Pi.one_def]
    | cons i L ih =>
      rw [List.map_cons, List.prod_cons, map_mul, Module.End.mul_apply,
        ih (List.nodup_cons.1 hL).2]
      cases hi : side i
      · rw [legAction_singleLeg_left h hinj hi, ← legProd_mulSingle, ← map_mul]
        refine congrArg _ (funext fun j ↦ ?_)
        rcases eq_or_ne j i with rfl | hj <;> simp [(List.nodup_cons.1 hL).1, *]
      · rw [legAction_singleLeg_right h hinj hi, ← legProd_mulSingle, ← map_mul]
        refine congrArg _ (funext fun j ↦ ?_)
        rcases eq_or_ne j i with rfl | hj <;> simp [(List.nodup_cons.1 hL).1, *]
  simpa [legProd_apply, List.ofFn_eq_map] using key _ (List.nodup_finRange n)

end Action

end Canon.FormalQuantumGroup

end
