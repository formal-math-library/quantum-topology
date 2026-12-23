import Canon.Topology.Category.DeltaGenerated.Quillen.Compression

universe u

namespace DeltaGeneratedQuillen

open Topology unitInterval

/-- Two continuous maps on the two sets of a closed cover that agree on the overlap glue to one
continuous map. -/
theorem exists_glue {W Z : Type*} [TopologicalSpace W] [TopologicalSpace Z] {A B : Set W}
    (hA : IsClosed A) (hB : IsClosed B) (hAB : ∀ w, w ∈ A ∨ w ∈ B) (g₁ : C(A, Z)) (g₂ : C(B, Z))
    (h : ∀ w (ha : w ∈ A) (hb : w ∈ B), g₁ ⟨w, ha⟩ = g₂ ⟨w, hb⟩) :
    ∃ g : C(W, Z), (∀ a : A, g a = g₁ a) ∧ ∀ b : B, g b = g₂ b := by
  classical
  let g : W → Z := fun w =>
    if hw : w ∈ A then g₁ ⟨w, hw⟩ else g₂ ⟨w, (hAB w).resolve_left hw⟩
  have hgA : ∀ a : A, g a = g₁ a := fun a => dif_pos a.2
  have hgB : ∀ b : B, g b = g₂ b := fun b => by
    by_cases hb : (b : W) ∈ A
    · exact (dif_pos hb).trans (h b hb b.2)
    · exact dif_neg hb
  have hU : A ∪ B = Set.univ := Set.eq_univ_of_forall hAB
  have hc : Continuous g := by
    rw [← continuousOn_univ, ← hU]
    refine ContinuousOn.union_of_isClosed ?_ ?_ hA hB
    · rw [continuousOn_iff_continuous_domRestrict]
      convert g₁.continuous using 1
      funext a
      exact hgA a
    · rw [continuousOn_iff_continuous_domRestrict]
      convert g₂.continuous using 1
      funext b
      exact hgB b
  exact ⟨⟨g, hc⟩, hgA, hgB⟩

section Lifts

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

/-- The relative homotopy lifting property of a Serre fibration: a homotopy `H` of `Iⁿ` whose
start is lifted by `g` and whose restriction to `∂Iⁿ × I` is lifted by `K` (with `K` starting at
`g`) lifts to `G`, starting at `g` and equal to `K` on `∂Iⁿ × I`. -/
theorem exists_lift_rel {p : C(X, Y)} (hp : IsSerreFibration p) (n : ℕ) (g : C(I^(Fin n), X))
    (K : C(Cube.boundary (Fin n) × I, X)) (H : C((I^(Fin n)) × I, Y))
    (hK0 : ∀ b : Cube.boundary (Fin n), K (b, 0) = g b) (hH0 : ∀ c, H (c, 0) = p (g c))
    (hHK : ∀ (b : Cube.boundary (Fin n)) t, H (b, t) = p (K (b, t))) :
    ∃ G : C((I^(Fin n)) × I, X), (∀ c, G (c, 0) = g c) ∧
      (∀ (b : Cube.boundary (Fin n)) t, G (b, t) = K (b, t)) ∧ p.comp G = H := by
  let A : Set (openBox n) := {z | z.1.2 = 0}
  let B : Set (openBox n) := {z | z.1.1 ∈ Cube.boundary (Fin n)}
  have hA : IsClosed A :=
    isClosed_eq (continuous_snd.comp continuous_subtype_val) continuous_const
  have hB : IsClosed B :=
    (isClosed_boundary n).preimage (continuous_fst.comp continuous_subtype_val)
  let g₁ : C(A, X) := ⟨fun a => g a.1.1.1,
    g.continuous.comp (continuous_fst.comp (continuous_subtype_val.comp continuous_subtype_val))⟩
  let g₂ : C(B, X) := ⟨fun b => K (⟨b.1.1.1, b.2⟩, b.1.1.2),
    K.continuous.comp (((continuous_fst.comp
      (continuous_subtype_val.comp continuous_subtype_val)).subtype_mk _).prodMk
      (continuous_snd.comp (continuous_subtype_val.comp continuous_subtype_val)))⟩
  obtain ⟨u, hu1, hu2⟩ := exists_glue hA hB (fun z => z.2) g₁ g₂ (fun w ha hb => by
    change g w.1.1 = K (⟨w.1.1, hb⟩, w.1.2)
    rw [show w.1.2 = 0 from ha, hK0])
  obtain ⟨G, hG, hpG⟩ := exists_lift_openBox hp n u H (fun z => by
    rcases z.2 with h | h
    · rw [hu1 ⟨z, h⟩]
      change H z.1 = p (g z.1.1)
      rw [← hH0, ← h]
    · rw [hu2 ⟨z, h⟩]
      exact hHK ⟨z.1.1, h⟩ z.1.2)
  refine ⟨G, fun c => ?_, fun b t => ?_, hpG⟩
  · rw [hG ⟨(c, 0), Or.inl rfl⟩]
    exact hu1 ⟨⟨(c, 0), Or.inl rfl⟩, rfl⟩
  · rw [hG ⟨(b, t), Or.inr b.2⟩]
    exact hu2 ⟨⟨(b, t), Or.inr b.2⟩, b.2⟩

/-- The last `n` coordinates of a point of `Iⁿ⁺¹`. -/
def cubeTail {n : ℕ} (x : I^(Fin (n + 1))) : I^(Fin n) := fun j => x j.succ

/-- `cubeTail` is continuous. -/
theorem continuous_cubeTail (n : ℕ) : Continuous (cubeTail (n := n)) :=
  continuous_pi fun j => continuous_apply j.succ

/-- A point of `Iⁿ⁺¹` is its first coordinate followed by its tail. -/
theorem cubeCons_self {n : ℕ} (x : I^(Fin (n + 1))) : cubeCons (x 0) (cubeTail x) = x :=
  Fin.cons_self_tail x

/-- A point of the open box, put into `Iⁿ⁺¹` with its height first, lies on `∂Iⁿ⁺¹`. -/
theorem cubeCons_mem_boundary {n : ℕ} {z : (I^(Fin n)) × I} (hz : z ∈ openBox n) :
    cubeCons z.2 z.1 ∈ Cube.boundary (Fin (n + 1)) :=
  (mem_boundary_succ_iff _).2 (hz.imp (fun h => Or.inl h) id)

/-- The retraction of `Iⁿ⁺¹` onto the bottom and the sides of its boundary: the open box of the
tail over the first coordinate. -/
noncomputable def lowerRetr (n : ℕ) : C(I^(Fin (n + 1)), Cube.boundary (Fin (n + 1))) :=
  ⟨fun x => ⟨cubeCons (boxProj n (cubeTail x, x 0)).2 (boxProj n (cubeTail x, x 0)).1,
    cubeCons_mem_boundary (boxProj_mem _)⟩, by
    have hφ : Continuous fun x : I^(Fin (n + 1)) => boxProj n (cubeTail x, x 0) :=
      (boxProj n).continuous.comp ((continuous_cubeTail n).prodMk (continuous_apply 0))
    exact ((continuous_cubeCons n).comp (hφ.snd.prodMk hφ.fst)).subtype_mk _⟩

/-- The retraction is the identity on the bottom and the sides. -/
theorem lowerRetr_of_mem {n : ℕ} {x : I^(Fin (n + 1))} (hx : (cubeTail x, x 0) ∈ openBox n) :
    (lowerRetr n x : I^(Fin (n + 1))) = x := by
  change cubeCons (boxProj n (cubeTail x, x 0)).2 (boxProj n (cubeTail x, x 0)).1 = x
  rw [boxProj_of_mem hx]
  exact cubeCons_self x

/-- The homotopy lifting property of a Serre fibration for the boundary `∂Iⁿ`. -/
theorem exists_lift_boundary {p : C(X, Y)} (hp : IsSerreFibration p) (n : ℕ)
    (g : C(Cube.boundary (Fin n), X)) (H : C(Cube.boundary (Fin n) × I, Y))
    (h0 : ∀ b, H (b, 0) = p (g b)) :
    ∃ G : C(Cube.boundary (Fin n) × I, X), (∀ b, G (b, 0) = g b) ∧ p.comp G = H := by
  cases n with
  | zero =>
    refine ⟨⟨fun q => isEmptyElim q.1, ⟨fun _ _ => ?_⟩⟩, fun b => isEmptyElim b,
      ContinuousMap.ext fun q => isEmptyElim q.1⟩
    convert isOpen_empty
    exact Set.eq_empty_of_forall_notMem fun q _ => isEmptyElim q.1
  | succ k =>
    obtain ⟨G', hG'0, hpG'⟩ := hp (k + 1) (g.comp (lowerRetr k))
      (H.comp ((lowerRetr k).prodMap (ContinuousMap.id I))) (fun x => h0 _)
    have hR : ∀ b : Cube.boundary (Fin (k + 1)), (cubeTail b.1, b.1 0) ∈ openBox k →
        lowerRetr k b = b := fun b hb => Subtype.ext (lowerRetr_of_mem hb)
    have htop : ∀ c : I^(Fin k), cubeCons 1 c ∈ Cube.boundary (Fin (k + 1)) := fun c =>
      (mem_boundary_succ_iff _).2 (Or.inl (Or.inr rfl))
    let top : C(I^(Fin k), Cube.boundary (Fin (k + 1))) :=
      ⟨fun c => ⟨cubeCons 1 c, htop c⟩,
        ((continuous_cubeCons k).comp (continuous_const.prodMk continuous_id)).subtype_mk _⟩
    have hRtop : ∀ b : Cube.boundary (Fin k), lowerRetr k (top b) = top b := fun b =>
      hR _ (Or.inr b.2)
    obtain ⟨GT, hGT0, hGTb, hpGT⟩ := exists_lift_rel hp k (g.comp top)
      ⟨fun q => G' (top q.1, q.2),
        G'.continuous.comp (((continuous_subtype_val.comp top.continuous).comp
          (continuous_subtype_val.comp continuous_fst)).prodMk continuous_snd)⟩
      (H.comp (top.prodMap (ContinuousMap.id I)))
      (fun b => by
        change G' (top b, 0) = g (top b)
        rw [hG'0]
        exact congrArg g (hRtop b))
      (fun c => h0 _)
      (fun b t => by
        change H (top b, t) = p (G' (top b, t))
        rw [← ContinuousMap.comp_apply p G', hpG']
        change H (top b, t) = H (lowerRetr k (top b), t)
        rw [hRtop])
    let A : Set (Cube.boundary (Fin (k + 1)) × I) := {q | q.1.1 0 = 1}
    let B : Set (Cube.boundary (Fin (k + 1)) × I) := {q | (cubeTail q.1.1, q.1.1 0) ∈ openBox k}
    have hA : IsClosed A :=
      isClosed_eq ((continuous_apply 0).comp (continuous_subtype_val.comp continuous_fst))
        continuous_const
    have hB : IsClosed B :=
      (isClosed_eq ((continuous_apply 0).comp (continuous_subtype_val.comp continuous_fst))
        continuous_const).union ((isClosed_boundary k).preimage
        ((continuous_cubeTail k).comp (continuous_subtype_val.comp continuous_fst)))
    have hAB : ∀ q, q ∈ A ∨ q ∈ B := fun q => by
      rcases (mem_boundary_succ_iff q.1.1).1 q.1.2 with (h | h) | h
      · exact Or.inr (Or.inl h)
      · exact Or.inl h
      · exact Or.inr (Or.inr h)
    have hxA : ∀ q ∈ A, top (cubeTail q.1.1) = q.1 := fun q hq => Subtype.ext (by
      change cubeCons 1 (cubeTail q.1.1) = q.1.1
      rw [← show q.1.1 0 = 1 from hq]
      exact cubeCons_self _)
    let g₁ : C(A, X) := ⟨fun q => GT (cubeTail q.1.1.1, q.1.2),
      GT.continuous.comp (((continuous_cubeTail k).comp (continuous_subtype_val.comp
        (continuous_fst.comp continuous_subtype_val))).prodMk
        (continuous_snd.comp continuous_subtype_val))⟩
    let g₂ : C(B, X) := ⟨fun q => G' (q.1.1.1, q.1.2),
      G'.continuous.comp ((continuous_subtype_val.comp (continuous_fst.comp
        continuous_subtype_val)).prodMk (continuous_snd.comp continuous_subtype_val))⟩
    obtain ⟨G, hG1, hG2⟩ := exists_glue hA hB hAB g₁ g₂ (fun q ha hb => by
      change GT (cubeTail q.1.1, q.2) = G' (q.1.1, q.2)
      have hb' : cubeTail q.1.1 ∈ Cube.boundary (Fin k) := hb.resolve_left fun h =>
        zero_ne_one (congrArg Subtype.val (h.symm.trans ha))
      rw [hGTb ⟨cubeTail q.1.1, hb'⟩]
      change G' (top (cubeTail q.1.1), q.2) = G' (q.1.1, q.2)
      rw [hxA q ha])
    refine ⟨G, fun b => ?_, ContinuousMap.ext fun q => ?_⟩
    · rcases hAB (b, 0) with h | h
      · rw [hG1 ⟨_, h⟩]
        change GT (cubeTail b.1, 0) = g b
        rw [hGT0]
        exact congrArg g (hxA (b, 0) h)
      · rw [hG2 ⟨_, h⟩]
        change G' (b.1, 0) = g b
        rw [hG'0]
        exact congrArg g (hR b h)
    · rcases hAB q with h | h
      · change p (G q) = H q
        rw [hG1 ⟨_, h⟩]
        change (p.comp GT) (cubeTail q.1.1, q.2) = H q
        rw [hpGT]
        change H (top (cubeTail q.1.1), q.2) = H q
        rw [hxA q h]
      · change p (G q) = H q
        rw [hG2 ⟨_, h⟩]
        change (p.comp G') (q.1.1, q.2) = H q
        rw [hpG']
        change H (lowerRetr k q.1, q.2) = H q
        rw [hR q.1 h]

/-- Fillers in the fibres of `p` in dimension `n`: every map `∂Iⁿ → X` into the fibre over `y`
extends to a map `Iⁿ → X` into the same fibre. -/
def HasFibreFillers (p : C(X, Y)) (n : ℕ) : Prop :=
  ∀ (y : Y) (f : C(Cube.boundary (Fin n), X)), (∀ b, p (f b) = y) →
    ∃ L : C(I^(Fin n), X), (∀ b : Cube.boundary (Fin n), L b = f b) ∧ ∀ c, p (L c) = y

/-- The contraction of `Iⁿ` to the corner `0`: `(c, τ) ↦ (1 - τ) c`. -/
noncomputable def cubeContract (n : ℕ) : C((I^(Fin n)) × I, I^(Fin n)) :=
  ⟨fun q k => clamp ((1 - (q.2 : ℝ)) * (q.1 k : ℝ)),
    continuous_pi fun k => clamp.continuous.comp ((continuous_const.sub
      (continuous_subtype_val.comp continuous_snd)).mul
      (continuous_subtype_val.comp ((continuous_apply k).comp continuous_fst)))⟩

/-- The contraction starts at the identity. -/
theorem cubeContract_zero {n : ℕ} (c : I^(Fin n)) : cubeContract n (c, 0) = c := funext fun k => by
  change clamp ((1 - ((0 : I) : ℝ)) * (c k : ℝ)) = c k
  rw [Set.Icc.coe_zero, sub_zero, one_mul, clamp_val]

/-- The contraction ends at the corner `0`. -/
theorem cubeContract_one {n : ℕ} (c : I^(Fin n)) : cubeContract n (c, 1) = fun _ => 0 :=
  funext fun k => by
    change clamp ((1 - ((1 : I) : ℝ)) * (c k : ℝ)) = 0
    rw [Set.Icc.coe_one, sub_self, zero_mul, clamp_zero]

/-- A Serre fibration with fillers in its fibres in every dimension has fillers for every square
from `∂Iⁿ → Iⁿ`. -/
theorem hasCubeLifts_of_hasFibreFillers {p : C(X, Y)} (hp : IsSerreFibration p)
    (h : ∀ n, HasFibreFillers p n) : HasCubeLifts p := by
  intro n f F hF
  let H : C((I^(Fin n)) × I, Y) := F.comp (cubeContract n)
  have hH0 : ∀ c, H (c, 0) = F c := fun c => congrArg F (cubeContract_zero c)
  have hH1 : ∀ c, H (c, 1) = F (fun _ => 0) := fun c => congrArg F (cubeContract_one c)
  obtain ⟨Gb, hGb0, hpGb⟩ := exists_lift_boundary hp n f
    (H.comp ((ContinuousMap.mk Subtype.val continuous_subtype_val).prodMap (ContinuousMap.id I)))
    (fun b => (hH0 b).trans (hF b))
  have hpGb' : ∀ b t, p (Gb (b, t)) = H (b, t) := fun b t =>
    DFunLike.congr_fun hpGb (b, t)
  obtain ⟨E, hE, hpE⟩ := h n (F fun _ => 0) (Gb.comp ⟨fun b => (b, 1), by fun_prop⟩)
    (fun b => (hpGb' b 1).trans (hH1 b))
  obtain ⟨G, hG0, hGb, hpG⟩ := exists_lift_rel hp n E
    (Gb.comp ((ContinuousMap.id _).prodMap ⟨σ, continuous_symm⟩))
    (H.comp ((ContinuousMap.id _).prodMap ⟨σ, continuous_symm⟩))
    (fun b => by
      change Gb (b, σ 0) = E b
      rw [symm_zero, hE b]
      rfl)
    (fun c => by
      change H (c, σ 0) = p (E c)
      rw [symm_zero, hH1, hpE])
    (fun b t => (hpGb' b (σ t)).symm)
  refine ⟨G.comp ⟨fun c => (c, 1), by fun_prop⟩, fun b => ?_, ContinuousMap.ext fun c => ?_⟩
  · change G (b, 1) = f b
    rw [hGb b 1]
    change Gb (b, σ 1) = f b
    rw [symm_one, hGb0]
  · change (p.comp G) (c, 1) = F c
    rw [hpG]
    change H (c, σ 1) = F c
    rw [symm_one, hH0]

/-- Fillers for every square give fillers in the fibres (the square over a constant map). -/
theorem hasFibreFillers_of_hasCubeLifts {p : C(X, Y)} (h : HasCubeLifts p) (n : ℕ) :
    HasFibreFillers p n := fun y f hf => by
  obtain ⟨L, hL, hpL⟩ := h n f (ContinuousMap.const _ y) fun b => (hf b).symm
  exact ⟨L, hL, fun c => DFunLike.congr_fun hpL c⟩

/-- Fillers in the fibres in dimension `0`: a Serre fibration onto on `π₀` is onto (lift a path
into the component). -/
theorem hasFibreFillers_zero {p : C(X, Y)} (hp : IsSerreFibration p)
    (h0 : Function.Surjective (pi0Map p)) : HasFibreFillers p 0 := fun y f _ => by
  obtain ⟨a, ha⟩ := h0 (ZerothHomotopy.mk y)
  obtain ⟨x, rfl⟩ := ZerothHomotopy.mk_surjective a
  obtain ⟨γ⟩ : Joined (p x) y := Quotient.exact ha
  obtain ⟨G, hG0, hpG⟩ := hp 0 (ContinuousMap.const _ x)
    ⟨fun q => γ q.2, γ.continuous.comp continuous_snd⟩ (fun _ => γ.source)
  refine ⟨ContinuousMap.const _ (G (cubePt0, 1)), fun b => isEmptyElim b, fun _ => ?_⟩
  change (p.comp G) (cubePt0, 1) = y
  rw [hpG]
  exact γ.target

/-- The fibres of `p` have trivial `πₖ` at every point, in cube form: a map `Iᵏ → X` into the
fibre over `y`, equal to `x₀` on `∂Iᵏ`, is homotopic in the fibre, rel `∂Iᵏ`, to the constant
map at `x₀`. -/
def FibreLoopsTrivial (p : C(X, Y)) (k : ℕ) : Prop :=
  ∀ (y : Y) (x₀ : X), p x₀ = y → ∀ γ : C(I^(Fin k), X),
    (∀ c ∈ Cube.boundary (Fin k), γ c = x₀) → (∀ c, p (γ c) = y) →
      ∃ Ψ : C((I^(Fin k)) × I, X), (∀ c, Ψ (c, 0) = γ c) ∧ (∀ c, Ψ (c, 1) = x₀) ∧
        (∀ c ∈ Cube.boundary (Fin k), ∀ t, Ψ (c, t) = x₀) ∧ ∀ q, p (Ψ q) = y

/-- The bottom corner `0` of `Iⁿ⁺¹`, on the boundary. -/
def cornerZero (n : ℕ) : Cube.boundary (Fin (n + 1)) := ⟨fun _ => 0, ⟨0, Or.inl rfl⟩⟩

/-- The retraction fixes the bottom corner. -/
theorem lowerRetr_zero (n : ℕ) : lowerRetr n (fun _ => 0) = cornerZero n :=
  Subtype.ext (lowerRetr_of_mem (Or.inl rfl))

/-- Fillers in the fibres in dimension `k + 1` from trivial `πₖ` of the fibres. -/
theorem hasFibreFillers_succ {p : C(X, Y)} (hp : IsSerreFibration p) (k : ℕ)
    (hk : FibreLoopsTrivial p k) : HasFibreFillers p (k + 1) := by
  intro y f hf
  let κ : C(Cube.boundary (Fin (k + 1)) × I, Cube.boundary (Fin (k + 1))) :=
    (lowerRetr k).comp ((cubeContract (k + 1)).comp
      ((ContinuousMap.mk Subtype.val continuous_subtype_val).prodMap (ContinuousMap.id I)))
  have hκ0 : ∀ b : Cube.boundary (Fin (k + 1)), (cubeTail b.1, b.1 0) ∈ openBox k →
      κ (b, 0) = b := fun b hb => by
    change lowerRetr k (cubeContract (k + 1) (b.1, 0)) = b
    rw [cubeContract_zero]
    exact Subtype.ext (lowerRetr_of_mem hb)
  have hκ1 : ∀ b, κ (b, 1) = cornerZero k := fun b => by
    change lowerRetr k (cubeContract (k + 1) (b.1, 1)) = cornerZero k
    rw [cubeContract_one, lowerRetr_zero]
  have htop : ∀ c : I^(Fin k), cubeCons 1 c ∈ Cube.boundary (Fin (k + 1)) := fun c =>
    (mem_boundary_succ_iff _).2 (Or.inl (Or.inr rfl))
  let top : C(I^(Fin k), Cube.boundary (Fin (k + 1))) :=
    ⟨fun c => ⟨cubeCons 1 c, htop c⟩,
      ((continuous_cubeCons k).comp (continuous_const.prodMk continuous_id)).subtype_mk _⟩
  obtain ⟨Φ, hΦ0, hΦb, hpΦ⟩ := exists_lift_rel hp k (f.comp top)
    ((f.comp κ).comp ((top.comp (ContinuousMap.mk Subtype.val continuous_subtype_val)).prodMap
      (ContinuousMap.id I)))
    (ContinuousMap.const _ y)
    (fun b => by
      change f (κ (top b, 0)) = f (top b)
      rw [hκ0 (top b) (Or.inr b.2)])
    (fun c => (hf _).symm) (fun b t => (hf _).symm)
  have hpΦ' : ∀ q, p (Φ q) = y := fun q => DFunLike.congr_fun hpΦ q
  obtain ⟨Ψ, hΨ0, hΨ1, hΨb, hpΨ⟩ := hk y (f (cornerZero k)) (hf _) (Φ.comp ⟨fun c => (c, 1),
    by fun_prop⟩) (fun c hc => by
      change Φ (c, 1) = f (cornerZero k)
      rw [hΦb ⟨c, hc⟩ 1]
      change f (κ (top c, 1)) = f (cornerZero k)
      rw [hκ1]) (fun c => hpΦ' _)
  let A : Set (Cube.boundary (Fin (k + 1)) × I) := {q | q.1.1 0 = 1}
  let B : Set (Cube.boundary (Fin (k + 1)) × I) := {q | (cubeTail q.1.1, q.1.1 0) ∈ openBox k}
  have hA : IsClosed A :=
    isClosed_eq ((continuous_apply 0).comp (continuous_subtype_val.comp continuous_fst))
      continuous_const
  have hB : IsClosed B :=
    (isClosed_eq ((continuous_apply 0).comp (continuous_subtype_val.comp continuous_fst))
      continuous_const).union ((isClosed_boundary k).preimage
      ((continuous_cubeTail k).comp (continuous_subtype_val.comp continuous_fst)))
  have hAB : ∀ q, q ∈ A ∨ q ∈ B := fun q => by
    rcases (mem_boundary_succ_iff q.1.1).1 q.1.2 with (h | h) | h
    · exact Or.inr (Or.inl h)
    · exact Or.inl h
    · exact Or.inr (Or.inr h)
  have hxA : ∀ q ∈ A, top (cubeTail q.1.1) = q.1 := fun q hq => Subtype.ext (by
    change cubeCons 1 (cubeTail q.1.1) = q.1.1
    rw [← show q.1.1 0 = 1 from hq]
    exact cubeCons_self _)
  let g₁ : C(A, X) := ⟨fun q => Φ (cubeTail q.1.1.1, q.1.2),
    Φ.continuous.comp (((continuous_cubeTail k).comp (continuous_subtype_val.comp
      (continuous_fst.comp continuous_subtype_val))).prodMk
      (continuous_snd.comp continuous_subtype_val))⟩
  let g₂ : C(B, X) := ⟨fun q => f (κ q.1), f.continuous.comp (κ.continuous.comp
    continuous_subtype_val)⟩
  obtain ⟨D, hD1, hD2⟩ := exists_glue hA hB hAB g₁ g₂ (fun q ha hb => by
    change Φ (cubeTail q.1.1, q.2) = f (κ q)
    have hb' : cubeTail q.1.1 ∈ Cube.boundary (Fin k) := hb.resolve_left fun h =>
      zero_ne_one (congrArg Subtype.val (h.symm.trans ha))
    rw [hΦb ⟨cubeTail q.1.1, hb'⟩]
    change f (κ (top (cubeTail q.1.1), q.2)) = f (κ q)
    rw [hxA q ha])
  have hpD : ∀ q, p (D q) = y := fun q => by
    rcases hAB q with h | h
    · rw [hD1 ⟨q, h⟩]
      exact hpΦ' _
    · rw [hD2 ⟨q, h⟩]
      exact hf _
  let L₁ : C(I^(Fin (k + 1)), X) := Ψ.comp ⟨fun x => (cubeTail x, σ (x 0)),
    (continuous_cubeTail k).prodMk (continuous_symm.comp (continuous_apply 0))⟩
  have hL₁ : ∀ b : Cube.boundary (Fin (k + 1)), D (b, 1) = L₁ b := fun b => by
    rcases hAB (b, 1) with h | h
    · rw [hD1 ⟨_, h⟩]
      change Φ (cubeTail b.1, 1) = Ψ (cubeTail b.1, σ (b.1 0))
      rw [show b.1 0 = 1 from h, symm_one, hΨ0]
      rfl
    · rw [hD2 ⟨_, h⟩]
      change f (κ (b, 1)) = Ψ (cubeTail b.1, σ (b.1 0))
      rw [hκ1]
      rcases h with h | h
      · rw [show b.1 0 = 0 from h, symm_zero, hΨ1]
      · rw [hΨb _ h]
  obtain ⟨G, hG0, hGb, hpG⟩ := exists_lift_rel hp (k + 1) L₁
    (D.comp ((ContinuousMap.id _).prodMap ⟨σ, continuous_symm⟩)) (ContinuousMap.const _ y)
    (fun b => by
      change D (b, σ 0) = L₁ b
      rw [symm_zero, hL₁])
    (fun c => (hpΨ _).symm) (fun b t => (hpD _).symm)
  refine ⟨G.comp ⟨fun c => (c, 1), by fun_prop⟩, fun b => ?_, fun c => ?_⟩
  · change G (b, 1) = f b
    rw [hGb b 1]
    change D (b, σ 1) = f b
    rw [symm_one]
    rcases hAB (b, 0) with h | h
    · rw [hD1 ⟨_, h⟩]
      change Φ (cubeTail b.1, 0) = f b
      rw [hΦ0]
      exact congrArg f (hxA (b, 0) h)
    · rw [hD2 ⟨_, h⟩]
      exact congrArg f (hκ0 b h)
  · change (p.comp G) (c, 1) = y
    rw [hpG]
    rfl

/-- A Serre fibration whose fibres have trivial `πₖ` at every point, for every `k`, and which is
onto on `π₀`, has fillers for every square from `∂Iⁿ → Iⁿ`. -/
theorem hasCubeLifts_of_fibreLoopsTrivial {p : C(X, Y)} (hp : IsSerreFibration p)
    (h0 : Function.Surjective (pi0Map p)) (hk : ∀ k, FibreLoopsTrivial p k) :
    HasCubeLifts p :=
  hasCubeLifts_of_hasFibreFillers hp fun n => by
    cases n with
    | zero => exact hasFibreFillers_zero hp h0
    | succ k => exact hasFibreFillers_succ hp k (hk k)

end Lifts

end DeltaGeneratedQuillen
