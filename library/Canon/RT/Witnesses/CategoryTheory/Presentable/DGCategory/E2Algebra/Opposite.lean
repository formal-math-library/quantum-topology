import Canon.CategoryTheory.Presentable.DGCategory.E2Algebra.Opposite
import Mathlib.Algebra.Ring.Int.Parity
import Mathlib.Tactic.Ring

universe w v

open CategoryTheory Quiver GradedLinearQuiver CochainComplex.HomComplex

namespace RT.Witnesses.CategoryTheory.Presentable.DGCategory.E2Algebra.Opposite

section ch

variable {k : Type w} [CommRing k]

instance (X Y : CochainComplex (ModuleCat.{v} k) ℤ) :
    AddCommGroup ((chainComplexes.{w, v} k).Hom X Y) :=
  GradedLinearQuiver.addCommGroup (chainComplexes.{w, v} k) X Y

instance (X Y : CochainComplex (ModuleCat.{v} k) ℤ) :
    Module k ((chainComplexes.{w, v} k).Hom X Y) :=
  GradedLinearQuiver.module (chainComplexes.{w, v} k) X Y

/-- The cochain underlying a homogeneous arrow of `Ch`. -/
def cochainOf {X Y : CochainComplex (ModuleCat.{v} k) ℤ}
    (e : @Quiver.Hom (chainComplexes.{w, v} k).Obj _ X Y) : Cochain X Y e.1 :=
  (DirectSum.component k ℤ (fun n => ULift.{max w (v + 1)} (Cochain X Y n)) e.1 e.2.1).down

theorem cochainOf_chainHom {X Y : CochainComplex (ModuleCat.{v} k) ℤ} {n : ℤ}
    (c : Cochain X Y n) (h : chainHom.{w} c ∈ (chainComplexes.{w, v} k).homDeg X Y n) :
    cochainOf.{w} ⟨n, ⟨chainHom c, h⟩⟩ = c := by
  simp only [cochainOf, chainHom]
  erw [DirectSum.component.lof_self]

theorem cochainOf_zero {X Y : CochainComplex (ModuleCat.{v} k) ℤ} {n : ℤ}
    (h : (0 : (chainComplexes.{w, v} k).Hom X Y) ∈ (chainComplexes.{w, v} k).homDeg X Y n) :
    cochainOf.{w} ⟨n, ⟨0, h⟩⟩ = 0 := by
  simp only [cochainOf]; erw [map_zero]; rfl

theorem cochainOf_add {X Y : CochainComplex (ModuleCat.{v} k) ℤ} {n : ℤ}
    (f g : (chainComplexes.{w, v} k).homDeg X Y n) :
    cochainOf.{w} ⟨n, f + g⟩ = cochainOf ⟨n, f⟩ + cochainOf ⟨n, g⟩ := by
  simp only [cochainOf]; erw [map_add]; rfl

theorem cochainOf_smul {X Y : CochainComplex (ModuleCat.{v} k) ℤ} {n : ℤ} (c : k)
    (f : (chainComplexes.{w, v} k).homDeg X Y n) :
    cochainOf.{w} ⟨n, c • f⟩ = c • cochainOf ⟨n, f⟩ := by
  simp only [cochainOf]; erw [map_smul]; rfl

theorem chainHom_mem {X Y : CochainComplex (ModuleCat.{v} k) ℤ} {n : ℤ} (c : Cochain X Y n) :
    chainHom.{w} c ∈ (chainComplexes.{w, v} k).homDeg X Y n :=
  LinearMap.mem_range_self
    (DirectSum.lof k ℤ (fun n => ULift.{max w (v + 1)} (Cochain X Y n)) n) (ULift.up c)

theorem chainHom_zero {X Y : CochainComplex (ModuleCat.{v} k) ℤ} {n : ℤ} :
    chainHom.{w} (0 : Cochain X Y n) = 0 := by
  exact (DirectSum.lof k ℤ (fun n => ULift.{max w (v + 1)} (Cochain X Y n)) n).map_zero

theorem chainHom_add {X Y : CochainComplex (ModuleCat.{v} k) ℤ} {n : ℤ} (c c' : Cochain X Y n) :
    chainHom.{w} (c + c') = chainHom c + chainHom c' := by
  exact (DirectSum.lof k ℤ (fun n => ULift.{max w (v + 1)} (Cochain X Y n)) n)
    |>.map_add (ULift.up c) (ULift.up c')

theorem chainHom_smul {X Y : CochainComplex (ModuleCat.{v} k) ℤ} {n : ℤ} (a : k)
    (c : Cochain X Y n) : chainHom.{w} (a • c) = a • chainHom c := by
  exact (DirectSum.lof k ℤ (fun n => ULift.{max w (v + 1)} (Cochain X Y n)) n)
    |>.map_smul a (ULift.up c)

theorem chainHom_zsmul {X Y : CochainComplex (ModuleCat.{v} k) ℤ} {n : ℤ} (a : ℤ)
    (c : Cochain X Y n) : chainHom.{w} (a • c) = a • chainHom c := by
  exact map_zsmul (DirectSum.lof k ℤ (fun n => ULift.{max w (v + 1)} (Cochain X Y n)) n)
    a (ULift.up c)

theorem chainHom_units_smul {X Y : CochainComplex (ModuleCat.{v} k) ℤ} {n : ℤ} (a : ℤˣ)
    (c : Cochain X Y n) : chainHom.{w} (a • c) = (a : ℤ) • chainHom c :=
  chainHom_zsmul _ _

/-- The operations of `Ch`: `μ¹ = chainMu1`, `μ² = chainMu2`, all others `0`. -/
def chμ {X : (chainComplexes.{w, v} k).Obj} :
    ∀ {Y : (chainComplexes.{w, v} k).Obj}, Path X Y → (chainComplexes.{w, v} k).Hom X Y
  | _, .nil => 0
  | _, .cons .nil e => chainHom (chainMu1 (cochainOf e)
      (pathDeg (Path.nil.cons e) + 2 - ((Path.nil.cons e).length : ℤ)))
  | _, .cons (.cons .nil e₁) e₂ => chainHom (chainMu2 (cochainOf e₁) (cochainOf e₂)
      (pathDeg_pair e₁ e₂).symm)
  | _, .cons (.cons (.cons _ _) _) _ => 0

theorem chμ_eq_zero {X : (chainComplexes.{w, v} k).Obj} :
    ∀ {Y : (chainComplexes.{w, v} k).Obj} (p : Path X Y), 3 ≤ p.length → chμ.{w, v} p = 0
  | _, .nil, h => rfl
  | _, .cons .nil _, h => by simp at h
  | _, .cons (.cons .nil _) _, h => by simp at h
  | _, .cons (.cons (.cons _ _) _) _, _ => rfl

theorem chμ_mem {X : (chainComplexes.{w, v} k).Obj} :
    ∀ {Y : (chainComplexes.{w, v} k).Obj} (p : Path X Y),
      chμ.{w, v} p ∈ (chainComplexes.{w, v} k).homDeg X Y (pathDeg p + 2 - p.length)
  | _, .nil => zero_mem _
  | _, .cons .nil _ => chainHom_mem _
  | _, .cons (.cons .nil _) _ => chainHom_mem _
  | _, .cons (.cons (.cons _ _) _) _ => zero_mem _

theorem chainHom_chainMu1_congr {X Y : CochainComplex (ModuleCat.{v} k) ℤ} {n : ℤ}
    (c : Cochain X Y n) {m m' : ℤ} (h : m = m') :
    chainHom.{w} (chainMu1 c m) = chainHom (chainMu1 c m') := by
  subst h; rfl

theorem chainHom_chainMu2_congr {X Y Z : CochainComplex (ModuleCat.{v} k) ℤ} {n₁ n₂ m m' : ℤ}
    (c₁ : Cochain X Y n₁) (c₂ : Cochain Y Z n₂) (h : n₁ + n₂ = m) (h' : n₁ + n₂ = m') :
    chainHom.{w} (chainMu2 c₁ c₂ h) = chainHom (chainMu2 c₁ c₂ h') := by
  subst h h'; rfl

theorem chμ_single {X Y : (chainComplexes.{w, v} k).Obj} (e : X ⟶ Y) :
    chμ.{w, v} (Path.nil.cons e) = chainHom (chainMu1 (cochainOf e) (e.1 + 1)) :=
  chainHom_chainMu1_congr _ (pathDeg_single e)

theorem chμ_pair {X Y Z : (chainComplexes.{w, v} k).Obj} (e₁ : X ⟶ Y) (e₂ : Y ⟶ Z) :
    chμ.{w, v} ((Path.nil.cons e₁).cons e₂) =
      chainHom (chainMu2 (cochainOf e₁) (cochainOf e₂) rfl) :=
  chainHom_chainMu2_congr _ _ _ _

theorem chainMu1_add {X Y : CochainComplex (ModuleCat.{v} k) ℤ} {n : ℤ} (c c' : Cochain X Y n)
    (m : ℤ) : chainMu1 (c + c') m = chainMu1 c m + chainMu1 c' m := by
  simp [chainMu1, smul_add]

theorem chainMu1_smul {X Y : CochainComplex (ModuleCat.{v} k) ℤ} {n : ℤ} (a : k)
    (c : Cochain X Y n) (m : ℤ) : chainMu1 (a • c) m = a • chainMu1 c m := by
  simp [chainMu1, smul_comm a]

theorem chainMu2_add_left {X Y Z : CochainComplex (ModuleCat.{v} k) ℤ} {n₁ n₂ n₁₂ : ℤ}
    (c c' : Cochain X Y n₁) (c₂ : Cochain Y Z n₂) (h : n₁ + n₂ = n₁₂) :
    chainMu2 (c + c') c₂ h = chainMu2 c c₂ h + chainMu2 c' c₂ h := by
  simp [chainMu2, Cochain.add_comp, smul_add]

theorem chainMu2_add_right {X Y Z : CochainComplex (ModuleCat.{v} k) ℤ} {n₁ n₂ n₁₂ : ℤ}
    (c₁ : Cochain X Y n₁) (c c' : Cochain Y Z n₂) (h : n₁ + n₂ = n₁₂) :
    chainMu2 c₁ (c + c') h = chainMu2 c₁ c h + chainMu2 c₁ c' h := by
  simp [chainMu2, Cochain.comp_add, smul_add]

theorem chainMu2_smul_left {X Y Z : CochainComplex (ModuleCat.{v} k) ℤ} {n₁ n₂ n₁₂ : ℤ} (a : k)
    (c : Cochain X Y n₁) (c₂ : Cochain Y Z n₂) (h : n₁ + n₂ = n₁₂) :
    chainMu2 (a • c) c₂ h = a • chainMu2 c c₂ h := by
  simp [chainMu2, Cochain.smul_comp, smul_comm a]

theorem chainMu2_smul_right {X Y Z : CochainComplex (ModuleCat.{v} k) ℤ} {n₁ n₂ n₁₂ : ℤ} (a : k)
    (c₁ : Cochain X Y n₁) (c : Cochain Y Z n₂) (h : n₁ + n₂ = n₁₂) :
    chainMu2 c₁ (a • c) h = a • chainMu2 c₁ c h := by
  simp [chainMu2, Cochain.comp_smul, smul_comm a]

theorem length_ge_three {X Y Z W : (chainComplexes.{w, v} k).Obj} (p : Path X Y) (e : Y ⟶ Z)
    (s : Path Z W) (h : 2 ≤ p.length + s.length) : 3 ≤ ((p.cons e).comp s).length := by
  rw [Path.length_comp, Path.length_cons]; omega

theorem chμ_add {X Y Z W : (chainComplexes.{w, v} k).Obj} {n : ℤ} (p : Path X Y)
    (f g : (chainComplexes.{w, v} k).homDeg Y Z n) (s : Path Z W) :
    chμ.{w, v} ((p.cons ⟨n, f + g⟩).comp s) =
      chμ ((p.cons ⟨n, f⟩).comp s) + chμ ((p.cons ⟨n, g⟩).comp s) := by
  rcases s with _ | ⟨_ | ⟨s, e''⟩, e'⟩
  · rcases p with _ | ⟨_ | ⟨p, e''⟩, e⟩
    · simp only [Path.comp_nil]
      rw [chμ_single, chμ_single, chμ_single]
      dsimp only
      exact (congrArg (fun c => chainHom (chainMu1 c (n + 1))) (cochainOf_add f g)).trans
        ((congrArg chainHom (chainMu1_add _ _ _)).trans (chainHom_add _ _))
    · simp only [Path.comp_nil]
      rw [chμ_pair, chμ_pair, chμ_pair]
      dsimp only
      exact (congrArg (fun c => chainHom (chainMu2 (cochainOf e) c rfl)) (cochainOf_add f g)).trans
        ((congrArg chainHom (chainMu2_add_right _ _ _ _)).trans (chainHom_add _ _))
    · exact (add_zero 0).symm
  · rcases p with _ | ⟨p, e⟩
    · simp only [Path.comp_cons, Path.comp_nil]
      rw [chμ_pair, chμ_pair, chμ_pair]
      dsimp only
      exact (congrArg (fun c => chainHom (chainMu2 c (cochainOf e') rfl)) (cochainOf_add f g)).trans
        ((congrArg chainHom (chainMu2_add_left _ _ _ _)).trans (chainHom_add _ _))
    · rw [chμ_eq_zero, chμ_eq_zero, chμ_eq_zero, add_zero] <;>
        exact length_ge_three _ _ _ (by simp only [Path.length_cons]; omega)
  · rw [chμ_eq_zero, chμ_eq_zero, chμ_eq_zero, add_zero] <;>
      exact length_ge_three _ _ _ (by simp only [Path.length_cons]; omega)

theorem chμ_smul {X Y Z W : (chainComplexes.{w, v} k).Obj} {n : ℤ} (p : Path X Y) (a : k)
    (f : (chainComplexes.{w, v} k).homDeg Y Z n) (s : Path Z W) :
    chμ.{w, v} ((p.cons ⟨n, a • f⟩).comp s) = a • chμ ((p.cons ⟨n, f⟩).comp s) := by
  rcases s with _ | ⟨_ | ⟨s, e''⟩, e'⟩
  · rcases p with _ | ⟨_ | ⟨p, e''⟩, e⟩
    · simp only [Path.comp_nil]
      rw [chμ_single, chμ_single]
      dsimp only
      exact (congrArg (fun c => chainHom (chainMu1 c (n + 1))) (cochainOf_smul a f)).trans
        ((congrArg chainHom (chainMu1_smul _ _ _)).trans (chainHom_smul _ _))
    · simp only [Path.comp_nil]
      rw [chμ_pair, chμ_pair]
      dsimp only
      exact (congrArg (fun c => chainHom (chainMu2 (cochainOf e) c rfl)) (cochainOf_smul a f)).trans
        ((congrArg chainHom (chainMu2_smul_right _ _ _ _)).trans (chainHom_smul _ _))
    · exact (smul_zero a).symm
  · rcases p with _ | ⟨p, e⟩
    · simp only [Path.comp_cons, Path.comp_nil]
      rw [chμ_pair, chμ_pair]
      dsimp only
      exact (congrArg (fun c => chainHom (chainMu2 c (cochainOf e') rfl))
        (cochainOf_smul a f)).trans
        ((congrArg chainHom (chainMu2_smul_left _ _ _ _)).trans (chainHom_smul _ _))
    · rw [chμ_eq_zero, chμ_eq_zero, smul_zero] <;>
        exact length_ge_three _ _ _ (by simp only [Path.length_cons]; omega)
  · rw [chμ_eq_zero, chμ_eq_zero, smul_zero] <;>
      exact length_ge_three _ _ _ (by simp only [Path.length_cons]; omega)

theorem chμ_zero_entry {X Y Z W : (chainComplexes.{w, v} k).Obj} {n : ℤ} (p : Path X Y)
    (x : (chainComplexes.{w, v} k).Hom Y Z) (hx : x ∈ (chainComplexes.{w, v} k).homDeg Y Z n)
    (h0 : x = 0) (s : Path Z W) : chμ.{w, v} ((p.cons ⟨n, ⟨x, hx⟩⟩).comp s) = 0 := by
  subst h0
  have h := chμ_add p ⟨0, hx⟩ ⟨0, hx⟩ s
  rwa [show (⟨0, hx⟩ + ⟨0, hx⟩ : (chainComplexes.{w, v} k).homDeg Y Z n) = ⟨0, hx⟩ from
    Subtype.ext (add_zero 0), left_eq_add] at h

theorem cochainOf_chμ_single {X Y : (chainComplexes.{w, v} k).Obj} (e : X ⟶ Y)
    (h : chμ.{w, v} (Path.nil.cons e) ∈ (chainComplexes.{w, v} k).homDeg X Y
      (pathDeg (Path.nil.cons e) + 2 - ((Path.nil.cons e).length : ℤ))) :
    cochainOf.{w} ⟨pathDeg (Path.nil.cons e) + 2 - ((Path.nil.cons e).length : ℤ),
      ⟨chμ (Path.nil.cons e), h⟩⟩ =
    chainMu1 (cochainOf e) (pathDeg (Path.nil.cons e) + 2 - ((Path.nil.cons e).length : ℤ)) :=
  cochainOf_chainHom _ h

theorem cochainOf_chμ_pair {X Y Z : (chainComplexes.{w, v} k).Obj} (e₁ : X ⟶ Y) (e₂ : Y ⟶ Z)
    (h : chμ.{w, v} ((Path.nil.cons e₁).cons e₂) ∈ (chainComplexes.{w, v} k).homDeg X Z
      (pathDeg ((Path.nil.cons e₁).cons e₂) + 2 - (((Path.nil.cons e₁).cons e₂).length : ℤ))) :
    cochainOf.{w} ⟨pathDeg ((Path.nil.cons e₁).cons e₂) + 2 -
      (((Path.nil.cons e₁).cons e₂).length : ℤ), ⟨chμ ((Path.nil.cons e₁).cons e₂), h⟩⟩ =
    chainMu2 (cochainOf e₁) (cochainOf e₂) (pathDeg_pair e₁ e₂).symm :=
  cochainOf_chainHom _ h

theorem mem_splits {X : (chainComplexes.{w, v} k).Obj} :
    ∀ {Y : (chainComplexes.{w, v} k).Obj} (t : Path X Y),
      ∀ a ∈ splits t, a.2.1.length + a.2.2.length = t.length
  | _, .nil => by simp [splits]
  | _, .cons t e => by
    intro a ha
    simp only [splits, List.mem_append, List.mem_map, List.mem_singleton] at ha
    rcases ha with ⟨b, hb, rfl⟩ | rfl
    · simp [← mem_splits t b hb, Nat.add_assoc]
    · simp

theorem chμ_zero_entry' {X Y Z W : (chainComplexes.{w, v} k).Obj} {n : ℤ} (p : Path X Y)
    (x : (chainComplexes.{w, v} k).Hom Y Z) (hx : x ∈ (chainComplexes.{w, v} k).homDeg Y Z n)
    (h0 : x = 0) (s : Path Z W) : chμ.{w, v} ((p.cons ⟨n, ⟨x, hx⟩⟩).comp s) = 0 :=
  chμ_zero_entry p x hx h0 s

theorem chμ_zero_0 {X Y Z : (chainComplexes.{w, v} k).Obj} {n : ℤ} (p : Path X Y)
    (x : (chainComplexes.{w, v} k).Hom Y Z) (hx : x ∈ (chainComplexes.{w, v} k).homDeg Y Z n)
    (h0 : x = 0) : chμ.{w, v} (p.cons ⟨n, ⟨x, hx⟩⟩) = 0 :=
  chμ_zero_entry p x hx h0 .nil

theorem chμ_zero_1 {X Y Z W : (chainComplexes.{w, v} k).Obj} {n : ℤ} (p : Path X Y)
    (x : (chainComplexes.{w, v} k).Hom Y Z) (hx : x ∈ (chainComplexes.{w, v} k).homDeg Y Z n)
    (h0 : x = 0) (e : Z ⟶ W) : chμ.{w, v} ((p.cons ⟨n, ⟨x, hx⟩⟩).cons e) = 0 :=
  chμ_zero_entry p x hx h0 (Path.nil.cons e)

theorem chμ_zero_2 {X Y Z W V : (chainComplexes.{w, v} k).Obj} {n : ℤ} (p : Path X Y)
    (x : (chainComplexes.{w, v} k).Hom Y Z) (hx : x ∈ (chainComplexes.{w, v} k).homDeg Y Z n)
    (h0 : x = 0) (e : Z ⟶ W) (e' : W ⟶ V) :
    chμ.{w, v} (((p.cons ⟨n, ⟨x, hx⟩⟩).cons e).cons e') = 0 :=
  chμ_zero_entry p x hx h0 ((Path.nil.cons e).cons e')

theorem chμ_triple {X Y Z W : (chainComplexes.{w, v} k).Obj} (a : X ⟶ Y) (b : Y ⟶ Z)
    (c : Z ⟶ W) : chμ.{w, v} (((Path.nil.cons a).cons b).cons c) = 0 := rfl

theorem chμ_cons3 {X Y Z W V : (chainComplexes.{w, v} k).Obj} (p : Path X Y) (a : Y ⟶ Z)
    (b : Z ⟶ W) (c : W ⟶ V) : chμ.{w, v} (((p.cons a).cons b).cons c) = 0 := by
  rcases p with _ | ⟨_, _⟩ <;> rfl

theorem chμ_nil {X : (chainComplexes.{w, v} k).Obj} : chμ.{w, v} (Path.nil : Path X X) = 0 := rfl

/-- `μ¹(μ¹ a)`. -/
theorem chμ_11 {X Y : (chainComplexes.{w, v} k).Obj} (e : X ⟶ Y) (h) :
    chμ.{w, v} (Path.nil.cons ⟨pathDeg (Path.nil.cons e) + 2 - ((Path.nil.cons e).length : ℤ),
      ⟨chμ (Path.nil.cons e), h⟩⟩) =
    chainHom (chainMu1 (chainMu1 (cochainOf e)
      (pathDeg (Path.nil.cons e) + 2 - ((Path.nil.cons e).length : ℤ)))
      (pathDeg (Path.nil.cons e) + 2 - ((Path.nil.cons e).length : ℤ) + 1)) := by
  rw [chμ_single]; dsimp only; rw [cochainOf_chμ_single]

/-- `μ¹(μ²(a, b))`. -/
theorem chμ_12 {X Y Z : (chainComplexes.{w, v} k).Obj} (e₁ : X ⟶ Y) (e₂ : Y ⟶ Z) (h) :
    chμ.{w, v} (Path.nil.cons ⟨pathDeg ((Path.nil.cons e₁).cons e₂) + 2 -
      (((Path.nil.cons e₁).cons e₂).length : ℤ), ⟨chμ ((Path.nil.cons e₁).cons e₂), h⟩⟩) =
    chainHom (chainMu1 (chainMu2 (cochainOf e₁) (cochainOf e₂) (pathDeg_pair e₁ e₂).symm)
      (pathDeg ((Path.nil.cons e₁).cons e₂) + 2 - (((Path.nil.cons e₁).cons e₂).length : ℤ) + 1))
    := by
  rw [chμ_single]; dsimp only; rw [cochainOf_chμ_pair]

/-- `μ²(μ¹ a, b)`. -/
theorem chμ_21 {X Y Z : (chainComplexes.{w, v} k).Obj} (e₁ : X ⟶ Y) (e₂ : Y ⟶ Z) (h) :
    chμ.{w, v} ((Path.nil.cons (⟨pathDeg (Path.nil.cons e₁) + 2 -
      ((Path.nil.cons e₁).length : ℤ), ⟨chμ (Path.nil.cons e₁), h⟩⟩ : X ⟶ Y)).cons e₂) =
    chainHom (chainMu2 (chainMu1 (cochainOf e₁)
      (pathDeg (Path.nil.cons e₁) + 2 - ((Path.nil.cons e₁).length : ℤ))) (cochainOf e₂) rfl) := by
  rw [chμ_pair]; dsimp only; rw [cochainOf_chμ_single]

/-- `μ²(a, μ¹ b)`. -/
theorem chμ_22 {X Y Z : (chainComplexes.{w, v} k).Obj} (e₁ : X ⟶ Y) (e₂ : Y ⟶ Z) (h) :
    chμ.{w, v} ((Path.nil.cons e₁).cons ⟨pathDeg (Path.nil.cons e₂) + 2 -
      ((Path.nil.cons e₂).length : ℤ), ⟨chμ (Path.nil.cons e₂), h⟩⟩) =
    chainHom (chainMu2 (cochainOf e₁) (chainMu1 (cochainOf e₂)
      (pathDeg (Path.nil.cons e₂) + 2 - ((Path.nil.cons e₂).length : ℤ))) rfl) := by
  rw [chμ_pair]; dsimp only; rw [cochainOf_chμ_single]

/-- `μ²(μ²(a, b), c)`. -/
theorem chμ_2l {X Y Z W : (chainComplexes.{w, v} k).Obj} (e₁ : X ⟶ Y) (e₂ : Y ⟶ Z)
    (e₃ : Z ⟶ W) (h) :
    chμ.{w, v} ((Path.nil.cons (⟨pathDeg ((Path.nil.cons e₁).cons e₂) + 2 -
      (((Path.nil.cons e₁).cons e₂).length : ℤ), ⟨chμ ((Path.nil.cons e₁).cons e₂), h⟩⟩
        : X ⟶ Z)).cons
      e₃) =
    chainHom (chainMu2 (chainMu2 (cochainOf e₁) (cochainOf e₂) (pathDeg_pair e₁ e₂).symm)
      (cochainOf e₃) rfl) := by
  rw [chμ_pair]; dsimp only; rw [cochainOf_chμ_pair]

/-- `μ²(a, μ²(b, c))`. -/
theorem chμ_2r {X Y Z W : (chainComplexes.{w, v} k).Obj} (e₁ : X ⟶ Y) (e₂ : Y ⟶ Z)
    (e₃ : Z ⟶ W) (h) :
    chμ.{w, v} ((Path.nil.cons e₁).cons ⟨pathDeg ((Path.nil.cons e₂).cons e₃) + 2 -
      (((Path.nil.cons e₂).cons e₃).length : ℤ), ⟨chμ ((Path.nil.cons e₂).cons e₃), h⟩⟩) =
    chainHom (chainMu2 (cochainOf e₁)
      (chainMu2 (cochainOf e₂) (cochainOf e₃) (pathDeg_pair e₂ e₃).symm) rfl) := by
  rw [chμ_pair]; dsimp only; rw [cochainOf_chμ_pair]

theorem chainMu1_chainMu1 {X Y : CochainComplex (ModuleCat.{v} k) ℤ} {n : ℤ} (c : Cochain X Y n)
    (m m' : ℤ) : chainMu1 (chainMu1 c m) m' = 0 := by
  simp [chainMu1, δ_δ]

/-- The `d = 2` A∞-relation of `Ch` (Leibniz), degrees generic. -/
theorem chain_rel_two {X Y Z : CochainComplex (ModuleCat.{v} k) ℤ} {n₁ n₂ : ℤ}
    (c₁ : Cochain X Y n₁) (c₂ : Cochain Y Z n₂) {d₁ d₂ m D a b : ℤ} (h : n₁ + n₂ = m)
    (h₁ : d₁ + n₂ = a) (h₂ : n₁ + d₂ = b) (s₁ s₂ s₃ : ℤˣ) (hs₁ : s₁ = 1) (hs₂ : s₂ = 1)
    (hs₃ : s₃ = (n₁ - 1).negOnePow) (hd₁ : d₁ = n₁ + 1) (hd₂ : d₂ = n₂ + 1) (hD : D = m + 1)
    (ha : a = D) (hb : b = D) :
    (s₁ : ℤ) • chainHom.{w} (chainMu2 (chainMu1 c₁ d₁) c₂ h₁) +
        (s₂ : ℤ) • chainHom (chainMu1 (chainMu2 c₁ c₂ h) D) +
      (s₃ : ℤ) • chainHom (chainMu2 c₁ (chainMu1 c₂ d₂) h₂) = 0 := by
  subst hs₁ hs₂ hs₃ ha hb hD hd₁ hd₂ h
  simp only [Units.val_one, one_smul, ← chainHom_zsmul, ← chainHom_add]
  rw [← chainHom_zero.{w}]
  congr 1
  simp only [chainMu1, chainMu2, δ_units_smul, Cochain.units_smul_comp, Cochain.comp_units_smul]
  rw [δ_comp c₁ c₂ rfl (n₁ + 1) (n₂ + 1) (n₁ + n₂ + 1) (by ring) rfl rfl]
  obtain ⟨a, rfl | rfl⟩ := Int.even_or_odd' n₁ <;> obtain ⟨b, rfl | rfl⟩ := Int.even_or_odd' n₂ <;>
    simp [Int.negOnePow_add, Int.negOnePow_sub, smul_add, smul_neg, Units.neg_smul]

theorem chμ_relation_le_two {X Y : (chainComplexes.{w, v} k).Obj} (t : Path X Y)
    (ht : t.length ≤ 2) :
    insertionSum (fun q => ⟨_, chμ.{w, v} q, chμ_mem q⟩) chμ t = 0 := by
  rcases t with _ | ⟨_ | ⟨_ | ⟨t, e₀⟩, e₁⟩, e₂⟩
  all_goals simp only [insertionSum, splits, List.map_cons, List.map_nil, List.sum_cons,
    List.sum_nil, List.map_append, List.sum_append, List.nil_append, List.cons_append,
    Path.comp_nil, Path.comp_cons, chμ_zero_0 _ _ _ chμ_nil, chμ_zero_1 _ _ _ chμ_nil,
    chμ_zero_2 _ _ _ chμ_nil, chμ_zero_0 _ _ _ (chμ_triple _ _ _), chμ_11, chμ_12, chμ_21,
    chμ_22, chμ_2l, chμ_2r, smul_zero, add_zero, zero_add]
  · exact (congrArg (fun x => _ • x) ((congrArg chainHom (chainMu1_chainMu1 _ _ _)).trans
      chainHom_zero)).trans (smul_zero _)
  · exact chain_rel_two (cochainOf e₁) (cochainOf e₂) _ _ _ _ _ _ (by simp [pathDeg])
      (by simp [pathDeg]) (by simp [pathDeg]) (pathDeg_single e₁) (pathDeg_single e₂) rfl
      (by simp [pathDeg]; ring) (by simp [pathDeg]; ring)
  · simp at ht

/-- The `d = 3` A∞-relation of `Ch` (associativity), degrees generic. -/
theorem chain_rel_three {X Y Z W : CochainComplex (ModuleCat.{v} k) ℤ} {n₁ n₂ n₃ : ℤ}
    (c₁ : Cochain X Y n₁) (c₂ : Cochain Y Z n₂) (c₃ : Cochain Z W n₃) {m₁₂ m₂₃ a b : ℤ}
    (h₁₂ : n₁ + n₂ = m₁₂) (h : m₁₂ + n₃ = a) (h₂₃ : n₂ + n₃ = m₂₃) (h' : n₁ + m₂₃ = b)
    (s₁ s₂ : ℤˣ) (hs₁ : s₁ = 1) (hs₂ : s₂ = (n₁ - 1).negOnePow) (hab : a = b) :
    (s₁ : ℤ) • chainHom.{w} (chainMu2 (chainMu2 c₁ c₂ h₁₂) c₃ h) +
      (s₂ : ℤ) • chainHom (chainMu2 c₁ (chainMu2 c₂ c₃ h₂₃) h') = 0 := by
  subst hs₁ hs₂ hab h₁₂ h₂₃ h'
  simp only [Units.val_one, one_smul, ← chainHom_zsmul, ← chainHom_add]
  rw [← chainHom_zero.{w}]
  congr 1
  simp only [chainMu2, Cochain.units_smul_comp, Cochain.comp_units_smul, smul_smul]
  rw [Cochain.comp_assoc c₁ c₂ c₃ rfl rfl (add_assoc _ _ _)]
  obtain ⟨a, rfl | rfl⟩ := Int.even_or_odd' n₁ <;> obtain ⟨b, rfl | rfl⟩ := Int.even_or_odd' n₂ <;>
    simp [Int.negOnePow_add, Int.negOnePow_sub, smul_add, smul_neg, Units.neg_smul]

theorem chμ_relation_three {X Y Z W : (chainComplexes.{w, v} k).Obj} (e₁ : X ⟶ Y) (e₂ : Y ⟶ Z)
    (e₃ : Z ⟶ W) :
    insertionSum (fun q => ⟨_, chμ.{w, v} q, chμ_mem q⟩) chμ
      (((Path.nil.cons e₁).cons e₂).cons e₃) = 0 := by
  simp only [insertionSum, splits, List.map_cons, List.map_nil, List.sum_cons,
    List.sum_nil, List.map_append, List.sum_append, List.nil_append, List.cons_append,
    Path.comp_nil, Path.comp_cons, chμ_zero_0 _ _ _ chμ_nil, chμ_zero_1 _ _ _ chμ_nil,
    chμ_zero_2 _ _ _ chμ_nil, chμ_zero_0 _ _ _ (chμ_triple _ _ _), chμ_11, chμ_12, chμ_21,
    chμ_22, chμ_2l, chμ_2r, smul_zero, add_zero, zero_add, chμ_cons3, chμ_zero_0 _ 0 _ rfl]
  exact chain_rel_three (cochainOf e₁) (cochainOf e₂) (cochainOf e₃) _ _ _ _ _ _
    (by simp [pathDeg]) (by simp [pathDeg]) (by simp [pathDeg]; ring)

theorem chμ_eq_zero_of {X : (chainComplexes.{w, v} k).Obj} :
    ∀ {Y : (chainComplexes.{w, v} k).Obj} (p : Path X Y), p.length ≠ 1 → p.length ≠ 2 →
      chμ.{w, v} p = 0
  | _, .nil, _, _ => rfl
  | _, .cons .nil _, h, _ => absurd rfl h
  | _, .cons (.cons .nil _) _, _, h => absurd rfl h
  | _, .cons (.cons (.cons _ _) _) _, _, _ => rfl

theorem chμ_relation {X Y : (chainComplexes.{w, v} k).Obj} (t : Path X Y) :
    insertionSum (fun q => ⟨_, chμ.{w, v} q, chμ_mem q⟩) chμ t = 0 := by
  by_cases h4 : 4 ≤ t.length
  · refine List.sum_eq_zero fun _ hx => ?_
    obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hx
    refine List.sum_eq_zero fun _ hy => ?_
    obtain ⟨b, hb, rfl⟩ := List.mem_map.1 hy
    have la := mem_splits t a ha
    have lb := mem_splits a.2.2 b hb
    refine smul_eq_zero_of_right _ ?_
    by_cases hq : b.2.1.length = 1 ∨ b.2.1.length = 2
    · exact chμ_eq_zero _ (length_ge_three _ _ _ (by omega))
    · exact chμ_zero_entry _ _ _ (chμ_eq_zero_of _ (by omega) (by omega)) _
  · rcases t with _ | ⟨_ | ⟨_ | ⟨_ | ⟨t, e₀⟩, e₁⟩, e₂⟩, e₃⟩
    · exact chμ_relation_le_two _ (by simp)
    · exact chμ_relation_le_two _ (by simp)
    · exact chμ_relation_le_two _ (by simp)
    · exact chμ_relation_three _ _ _
    · simp at h4

/-- The dg category `Ch` of cochain complexes of `k`-modules as an A∞-category: `μ¹ = chainMu1`,
`μ² = chainMu2`, `μ^d = 0` for `d ≥ 3`. -/
def chA : AInfinityCategory (chainComplexes.{w, v} k) where
  μ := chμ
  μ_mem := chμ_mem
  μ_nil _ := rfl
  μ_add := chμ_add
  μ_smul := chμ_smul
  relation := chμ_relation

/-- `chA` is `Ch` in the sense of `AInfinityCategory.IsChainComplexes`. -/
theorem chA_isChainComplexes : (chA.{w, v} (k := k)).IsChainComplexes := by
  refine ⟨fun {X Y n} c => ?_, fun {X Y Z n₁ n₂} c₁ c₂ => ?_, fun p h => chμ_eq_zero p h⟩
  · change chμ (Path.nil.cons (chainArrow c)) = _
    refine (chμ_single (X := X) (Y := Y) _).trans ?_
    exact congrArg (fun x => chainHom (chainMu1 x (n + 1))) (cochainOf_chainHom c _)
  · change chμ ((Path.nil.cons (chainArrow c₁)).cons (chainArrow c₂)) = _
    refine (chμ_pair (X := X) (Y := Y) (Z := Z) _ _).trans ?_
    exact congrArg₂ (fun x y => chainHom (chainMu2 x y rfl)) (cochainOf_chainHom c₁ _)
      (cochainOf_chainHom c₂ _)

end ch

section algebra

/-- The grading of `ℚ` concentrated in degree `0`. -/
def ptDeg (n : ℤ) : Submodule ℚ ℚ := if n = 0 then ⊤ else ⊥

/-- One object, morphisms `ℚ` in degree `0`. -/
def pt : GradedLinearQuiver.{0, 0} ℚ where
  Obj := Unit
  Hom _ _ := ℚ
  addCommGroup _ _ := inferInstanceAs (AddCommGroup ℚ)
  module _ _ := inferInstanceAs (Module ℚ ℚ)
  homDeg _ _ := ptDeg
  isInternal _ _ := by
    rw [DirectSum.isInternal_submodule_iff_iSupIndep_and_iSup_eq_top]
    refine ⟨fun i => ?_, eq_top_iff.2 (le_iSup_of_le 0 (by simp [ptDeg]))⟩
    by_cases hi : i = 0
    · subst hi
      exact Disjoint.mono_right (iSup₂_le fun j hj => by simp [ptDeg, hj]) disjoint_bot_right
    · simp [ptDeg, hi]

/-- Value of an arrow of `pt`. -/
def val {X Y : pt.Obj} (e : X ⟶ Y) : ℚ := e.2.1

@[simp] theorem val_mk {X Y : pt.Obj} (n : ℤ) (a : ℚ) (h : a ∈ pt.homDeg X Y n) :
    val (⟨n, ⟨a, h⟩⟩ : X ⟶ Y) = a := rfl

/-- Values of a tuple of `pt`, first to last. -/
def vals {X : pt.Obj} : ∀ {Y : pt.Obj}, Path X Y → List ℚ
  | _, .nil => []
  | _, .cons p e => vals p ++ [val e]

/-- `[a, b] ↦ ab`, all other lists `↦ 0`. -/
def g2 : List ℚ → ℚ
  | [a, b] => a * b
  | _ => 0

theorem vals_comp {X Y : pt.Obj} (p : Path X Y) : ∀ {Z : pt.Obj} (q : Path Y Z),
    vals (p.comp q) = vals p ++ vals q
  | _, .nil => by simp [vals]
  | _, .cons q e => by simp [vals, vals_comp p q]

theorem length_vals {X : pt.Obj} : ∀ {Y : pt.Obj} (p : Path X Y), (vals p).length = p.length
  | _, .nil => rfl
  | _, .cons p e => by simp [vals, length_vals p]

theorem g2_of_length (l : List ℚ) (h : l.length ≠ 2) : g2 l = 0 := by
  rcases l with _ | ⟨a, _ | ⟨b, _ | ⟨c, l⟩⟩⟩ <;> simp_all [g2]

theorem g2_add (l₁ l₂ : List ℚ) (x y : ℚ) :
    g2 (l₁ ++ (x + y) :: l₂) = g2 (l₁ ++ x :: l₂) + g2 (l₁ ++ y :: l₂) := by
  rcases l₁ with _ | ⟨a, _ | ⟨b, l₁⟩⟩ <;> rcases l₂ with _ | ⟨c, _ | ⟨d, l₂⟩⟩ <;>
    simp [g2, add_mul, mul_add]

theorem g2_smul (l₁ l₂ : List ℚ) (c x : ℚ) : g2 (l₁ ++ (c * x) :: l₂) = c * g2 (l₁ ++ x :: l₂) := by
  rcases l₁ with _ | ⟨a, _ | ⟨b, l₁⟩⟩ <;> rcases l₂ with _ | ⟨d, _ | ⟨e, l₂⟩⟩ <;>
    simp [g2] <;> ring

theorem val_eq_zero {X Y : pt.Obj} (e : X ⟶ Y) (h : e.1 ≠ 0) : val e = 0 := by
  have h2 : val e ∈ ptDeg e.1 := e.2.2
  rwa [ptDeg, if_neg h, Submodule.mem_bot] at h2

theorem mem_splits_pt {X : pt.Obj} : ∀ {Y : pt.Obj} (t : Path X Y),
    ∀ a ∈ splits t, a.2.1.length + a.2.2.length = t.length
  | _, .nil => by simp [splits]
  | _, .cons t e => by
    intro a ha
    simp only [splits, List.mem_append, List.mem_map, List.mem_singleton] at ha
    rcases ha with ⟨b, hb, rfl⟩ | rfl
    · simp [← mem_splits_pt t b hb, Nat.add_assoc]
    · simp

theorem mulμ_mem {X Y : pt.Obj} (p : Path X Y) :
    (g2 (vals p) : pt.Hom X Y) ∈ pt.homDeg X Y (pathDeg p + 2 - p.length) := by
  show g2 (vals p) ∈ ptDeg _
  by_cases h : pathDeg p + 2 - p.length = 0
  · rw [ptDeg, if_pos h]; exact Submodule.mem_top
  rw [ptDeg, if_neg h, Submodule.mem_bot]
  rcases p with _ | ⟨_ | ⟨_ | ⟨p, z⟩, a⟩, b⟩
  · rfl
  · rfl
  · simp only [pathDeg, Path.length_cons, Path.length_nil] at h
    show val a * val b = 0
    by_cases ha : a.1 = 0
    · rw [val_eq_zero b (by omega), mul_zero]
    · rw [val_eq_zero a ha, zero_mul]
  · exact g2_of_length _ (by simp [vals, length_vals])

theorem mulμ_relation {X Y : pt.Obj} (t : Path X Y) :
    insertionSum (M := ℚ) (fun q => ⟨_, g2 (vals q), mulμ_mem q⟩) (fun p => g2 (vals p)) t = 0 := by
  by_cases h3 : t.length = 3
  · rcases t with _ | ⟨_ | ⟨_ | ⟨_ | ⟨p, w⟩, ⟨n, x⟩⟩, y⟩, z⟩ <;> simp at h3
    by_cases hn : n = 0
    · subst hn
      simp [insertionSum, splits, pathDeg, vals, g2, mul_assoc]
    · have hx : val (⟨n, x⟩ : X ⟶ _) = 0 := val_eq_zero _ hn
      simp [insertionSum, splits, pathDeg, vals, g2, hx]
  · refine List.sum_eq_zero fun _ hx => ?_
    obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hx
    refine List.sum_eq_zero fun _ hy => ?_
    obtain ⟨b, hb, rfl⟩ := List.mem_map.1 hy
    have la := mem_splits_pt t a ha
    have lb := mem_splits_pt a.2.2 b hb
    refine smul_eq_zero_of_right _ ?_
    simp only [vals_comp, vals, List.append_assoc, List.singleton_append]
    by_cases hq : b.2.1.length = 2
    · exact g2_of_length _ (by simp [length_vals]; omega)
    · have hx : g2 (vals b.2.1) = 0 := g2_of_length _ (by rwa [length_vals])
      simp only [val_mk, hx]
      simpa using g2_smul (vals a.2.1) (vals b.2.2) 0 0

/-- `ℚ` as a one-object A∞-category: `μ²` is multiplication, `μ^d = 0` for `d ≠ 2`. -/
def mulA : AInfinityCategory pt where
  μ p := g2 (vals p)
  μ_mem := mulμ_mem
  μ_nil _ := rfl
  μ_add p f g s := by
    simp only [vals_comp, vals, List.append_assoc, List.singleton_append]
    exact g2_add _ _ _ _
  μ_smul p c f s := by
    simp only [vals_comp, vals, List.append_assoc, List.singleton_append]
    exact g2_smul _ _ _ _
  relation := mulμ_relation

/-- `ℚ^opp`: `ℚ` is commutative and concentrated in degree `0`, so its opposite has the same
operations. -/
def oppA : AInfinityCategory pt.op := mulA

theorem vals_revPath {X : pt.Obj} : ∀ {Y : pt.Obj} (p : @Path pt.op.Obj _ X Y),
    vals (revPath p) = (vals p).reverse
  | _, .nil => rfl
  | _, .cons p e => by
    simp only [revPath]
    erw [vals_comp, vals_revPath p]
    simp [vals]
    rfl

/-- `oppA` is `ℚ^opp`: `μ^d_{opp}(b₁, …, b_d) = ± μ^d(b_d, …, b₁)` with Seidel's sign. -/
theorem oppA_isOpposite : mulA.IsOpposite oppA := by
  intro X Y p
  change g2 (vals p) = _ • g2 (vals (revPath p))
  rw [vals_revPath]
  by_cases h2 : p.length = 2
  · rcases p with _ | ⟨_ | ⟨_ | ⟨p, e₀⟩, e₁⟩, e₂⟩
    · exact absurd h2 (by change (0 : ℕ) ≠ 2; omega)
    · exact absurd h2 (by change 0 + 1 ≠ 2; omega)
    swap
    · exact absurd h2 (by change p.length + 1 + 1 + 1 ≠ 2; omega)
    have hs : revKoszul (Q := pt.op) ((Path.nil.cons e₁).cons e₂) +
        (((Path.nil.cons e₁).cons e₂).length : ℤ) - 1 = (e₁.1 - 1) * (e₂.1 - 1) + 1 := by
      change 0 + ((0 : ℤ) - ((0 : ℕ) : ℤ)) * (e₁.1 - 1) +
          ((0 + e₁.1) - ((0 + 1 : ℕ) : ℤ)) * (e₂.1 - 1) + ((0 + 1 + 1 : ℕ) : ℤ) - 1 = _
      push_cast
      ring
    rw [hs]
    by_cases h₁ : e₁.1 = 0
    · by_cases h₂ : e₂.1 = 0
      · rw [h₁, h₂, show (0 - 1) * (0 - 1) + 1 = (2 : ℤ) by norm_num,
          Int.negOnePow_even 2 even_two]
        simp only [vals, g2, List.nil_append, List.singleton_append, List.reverse_cons,
          List.reverse_nil, Units.val_one]
        rw [mul_comm]
        exact (one_smul ℤ _).symm
      · have hv : val e₂ = 0 := val_eq_zero e₂ h₂
        simp only [vals, g2, hv, List.nil_append, List.singleton_append, List.reverse_cons,
          List.reverse_nil, mul_zero, zero_mul]
        exact (smul_zero _).symm
    · have hv : val e₁ = 0 := val_eq_zero e₁ h₁
      simp only [vals, g2, hv, List.nil_append, List.singleton_append, List.reverse_cons,
        List.reverse_nil, mul_zero, zero_mul]
      exact (smul_zero _).symm
  · rw [g2_of_length _ (by erw [length_vals]; exact h2), g2_of_length _ (by
      erw [List.length_reverse, length_vals]; exact h2)]
    exact (smul_zero _).symm

end algebra

section module

/-- `ℚ` in every degree, zero differential: `⊕ₙ ℚ[n]`. -/
def qComplex : CochainComplex (ModuleCat.{0} ℚ) ℤ where
  X _ := ModuleCat.of ℚ ℚ
  d _ _ := 0
  shape _ _ _ := rfl
  d_comp_d' _ _ _ _ _ := Limits.zero_comp

/-- Multiplication by `v`, as a cochain of degree `d` of `qComplex`. -/
def ρv (v : ℚ) (d : ℤ) : Cochain qComplex qComplex d :=
  Cochain.mk fun _ _ _ => v • 𝟙 (ModuleCat.of ℚ ℚ)

theorem ρv_v (v : ℚ) (d p q : ℤ) (hpq : p + d = q) :
    (ρv v d).v p q hpq = v • 𝟙 (ModuleCat.of ℚ ℚ) := rfl

theorem ρv_zero (d : ℤ) : ρv 0 d = 0 :=
  Cochain.ext _ _ fun p q hpq => by rw [ρv_v, zero_smul, Cochain.zero_v]; rfl

theorem ρv_add (a b : ℚ) (d : ℤ) : ρv (a + b) d = ρv a d + ρv b d := by
  refine Cochain.ext _ _ fun p q hpq => ?_
  rw [Cochain.add_v, ρv_v, ρv_v, ρv_v, add_smul]; rfl

theorem ρv_mul (c a : ℚ) (d : ℤ) : ρv (c * a) d = c • ρv a d := by
  refine Cochain.ext _ _ fun p q hpq => ?_
  rw [Cochain.smul_v, ρv_v, ρv_v, mul_smul]; rfl

theorem ρv_comp (a b : ℚ) {d₁ d₂ d : ℤ} (h : d₁ + d₂ = d) :
    (ρv a d₁).comp (ρv b d₂) h = ρv (a * b) d := by
  refine Cochain.ext _ _ fun p q hpq => ?_
  have key : (a • 𝟙 (ModuleCat.of ℚ ℚ)) ≫ (b • 𝟙 (ModuleCat.of ℚ ℚ)) =
      (a * b) • 𝟙 (ModuleCat.of ℚ ℚ) := by
    rw [Linear.smul_comp, Linear.comp_smul, Category.id_comp, smul_smul]
  rw [Cochain.comp_v _ _ h p (p + d₁) q rfl (by omega), ρv_v, ρv_v, ρv_v]
  exact key

theorem δ_qComplex {n m : ℤ} (z : Cochain qComplex qComplex n) : δ n m z = 0 := by
  by_cases hnm : n + 1 = m
  · refine Cochain.ext _ _ fun p q hpq => ?_
    rw [δ_v n m hnm z p q hpq (q - 1) (p + 1) (by omega) (by omega)]
    rw [Cochain.zero_v]
    exact (congrArg₂ (· + ·) Limits.comp_zero
      ((congrArg _ Limits.zero_comp).trans (smul_zero _))).trans (add_zero 0)
  · exact δ_shape n m hnm z

/-- The components of the module: `F¹(a) = a · id`, `F^d = 0` for `d ≠ 1`. -/
def fmap {X : pt.op.Obj} : ∀ {Y : pt.op.Obj}, Path X Y →
    (chainComplexes.{0, 0} ℚ).Hom qComplex qComplex
  | _, .nil => 0
  | _, .cons .nil e => chainHom (ρv (val e)
      (pathDeg (Path.nil.cons e) + 1 - ((Path.nil.cons e).length : ℤ)))
  | _, .cons (.cons _ _) _ => 0

theorem fmap_mem {X : pt.op.Obj} : ∀ {Y : pt.op.Obj} (p : Path X Y),
    fmap p ∈ (chainComplexes.{0, 0} ℚ).homDeg qComplex qComplex (pathDeg p + 1 - p.length)
  | _, .nil => zero_mem _
  | _, .cons .nil _ => chainHom_mem _
  | _, .cons (.cons _ _) _ => zero_mem _

theorem fmap_eq_zero {X : pt.op.Obj} : ∀ {Y : pt.op.Obj} (p : Path X Y), p.length ≠ 1 →
    fmap p = 0
  | _, .nil, _ => rfl
  | _, .cons .nil _, h => absurd rfl h
  | _, .cons (.cons _ _) _, _ => rfl

theorem fmap_add {X Y Z W : pt.op.Obj} {n : ℤ} (p : Path X Y) (f g : pt.op.homDeg Y Z n)
    (s : Path Z W) : fmap ((p.cons ⟨n, f + g⟩).comp s) =
      fmap ((p.cons ⟨n, f⟩).comp s) + fmap ((p.cons ⟨n, g⟩).comp s) := by
  rcases s with _ | ⟨s, e'⟩
  · rcases p with _ | ⟨p, e⟩
    · exact (congrArg chainHom (ρv_add _ _ _)).trans (chainHom_add _ _)
    · rw [fmap_eq_zero, fmap_eq_zero, fmap_eq_zero, add_zero] <;>
        simp
  · rw [fmap_eq_zero, fmap_eq_zero, fmap_eq_zero, add_zero] <;>
      simp

theorem fmap_smul {X Y Z W : pt.op.Obj} {n : ℤ} (p : Path X Y) (c : ℚ) (f : pt.op.homDeg Y Z n)
    (s : Path Z W) : fmap ((p.cons ⟨n, c • f⟩).comp s) = c • fmap ((p.cons ⟨n, f⟩).comp s) := by
  rcases s with _ | ⟨s, e'⟩
  · rcases p with _ | ⟨p, e⟩
    · exact (congrArg chainHom (ρv_mul _ _ _)).trans (chainHom_smul _ _)
    · rw [fmap_eq_zero, fmap_eq_zero, smul_zero] <;> simp
  · rw [fmap_eq_zero, fmap_eq_zero, smul_zero] <;> simp

theorem fmap_zero_entry {X Y Z W : pt.op.Obj} {n : ℤ} (p : Path X Y) (x : pt.op.Hom Y Z)
    (hx : x ∈ pt.op.homDeg Y Z n) (h0 : x = 0) (s : Path Z W) :
    fmap ((p.cons ⟨n, ⟨x, hx⟩⟩).comp s) = 0 := by
  subst h0
  have h := fmap_add p ⟨0, hx⟩ ⟨0, hx⟩ s
  rwa [show (⟨0, hx⟩ + ⟨0, hx⟩ : pt.op.homDeg Y Z n) = ⟨0, hx⟩ from
    Subtype.ext (add_zero 0), left_eq_add] at h

/-- A tuple of `Ch` with a zero entry. -/
def HasZ {X : (chainComplexes.{0, 0} ℚ).Obj} : ∀ {Y : (chainComplexes.{0, 0} ℚ).Obj},
    Path X Y → Prop
  | _, .nil => False
  | _, .cons p e => HasZ p ∨ e.2.1 = 0

theorem chμ_hasZ {X : (chainComplexes.{0, 0} ℚ).Obj} : ∀ {Y : (chainComplexes.{0, 0} ℚ).Obj}
    (p : Path X Y), HasZ p → ∀ {W : (chainComplexes.{0, 0} ℚ).Obj} (s : Path Y W),
      chμ.{0, 0} (p.comp s) = 0
  | _, .nil, h, _, _ => h.elim
  | _, .cons p e, h, _, s => by
    rcases h with h | h
    · rw [cons_comp]; exact chμ_hasZ p h _
    · obtain ⟨n, x, hx⟩ := e
      exact chμ_zero_entry p x hx h s

theorem cuts_inv {X : pt.op.Obj} : ∀ {Y : pt.op.Obj} (t : Path X Y),
    ∀ c ∈ cuts (R := chainComplexes.{0, 0} ℚ) (φ := fun _ => qComplex)
      (fun p => ⟨_, fmap p, fmap_mem p⟩) t,
      HasZ c.2.1 ∨ c.2.1.length + c.2.2.length = t.length
  | _, .nil, c, hc => by
    simp only [cuts, List.mem_singleton] at hc
    subst hc
    exact Or.inr rfl
  | _, .cons t e, c, hc => by
    simp only [cuts, List.mem_flatMap] at hc
    obtain ⟨c', hc', hc⟩ := hc
    have ih := cuts_inv t c' hc'
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl
    · rcases ih with h | h
      · exact Or.inl h
      · right
        simp only [Path.length_cons]
        omega
    · rcases ih with h | h
      · exact Or.inl (Or.inl h)
      · by_cases h0 : c'.2.2.length = 0
        · right
          show c'.2.1.length + 1 + 0 = t.length + 1
          omega
        · exact Or.inl (Or.inr (fmap_eq_zero _ (by simp only [Path.length_cons]; omega)))

theorem fmap_relation_ge_three {X Y : pt.op.Obj} (t : Path X Y) (h3 : 3 ≤ t.length) :
    ((cuts (R := chainComplexes.{0, 0} ℚ) (φ := fun _ => qComplex)
      (fun p => ⟨_, fmap p, fmap_mem p⟩) t).map fun c =>
      chA.{0, 0}.μ (c.2.1.cons ⟨_, fmap c.2.2, fmap_mem c.2.2⟩)).sum =
    insertionSum (fun q => ⟨_, oppA.μ q, oppA.μ_mem q⟩) fmap t := by
  refine (List.sum_eq_zero fun _ hx => ?_).trans (List.sum_eq_zero fun _ hx => ?_).symm
  · obtain ⟨c, hc, rfl⟩ := List.mem_map.1 hx
    change chμ _ = 0
    rcases cuts_inv t c hc with h | h
    · exact chμ_hasZ _ h (Path.nil.cons (⟨_, fmap c.2.2, fmap_mem c.2.2⟩ :
        @Quiver.Hom (chainComplexes.{0, 0} ℚ).Obj _ qComplex qComplex))
    · by_cases h1 : c.2.2.length = 1
      · exact chμ_eq_zero _ (by show 3 ≤ c.2.1.length + 1; omega)
      · exact chμ_zero_0 _ _ _ (fmap_eq_zero _ h1)
  · obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hx
    refine List.sum_eq_zero fun _ hy => ?_
    obtain ⟨b, hb, rfl⟩ := List.mem_map.1 hy
    have la : a.2.1.length + a.2.2.length = t.length := mem_splits_pt t a ha
    have lb : b.2.1.length + b.2.2.length = a.2.2.length := mem_splits_pt a.2.2 b hb
    refine smul_eq_zero_of_right _ ?_
    by_cases hq : a.2.1.length + b.2.2.length = 0
    · exact fmap_zero_entry _ _ _ (g2_of_length _ (by
        rw [show (vals b.2.1).length = b.2.1.length from length_vals _]; omega)) _
    · exact fmap_eq_zero _ (by rw [Path.length_comp, Path.length_cons]; omega)

theorem fmap_cons_cons {X Y Z W : pt.op.Obj} (p : Path X Y) (a : Y ⟶ Z) (b : Z ⟶ W) :
    fmap ((p.cons a).cons b) = 0 := rfl

theorem fmap_nil {X : pt.op.Obj} : fmap (Path.nil : Path X X) = 0 := rfl

theorem chA_μ {X Y : (chainComplexes.{0, 0} ℚ).Obj} (p : Path X Y) : chA.{0, 0}.μ p = chμ p := rfl

theorem oppA_μ {X Y : pt.op.Obj} (p : Path X Y) : oppA.μ p = g2 (vals p) := rfl

theorem chainHom_ρv_congr {d d' : ℤ} (h : d = d') (v : ℚ) :
    chainHom.{0} (ρv v d) = chainHom (ρv v d') := by
  subst h; rfl

theorem chμ_single_q (e : @Quiver.Hom (chainComplexes.{0, 0} ℚ).Obj _ qComplex qComplex) :
    chμ.{0, 0} (Path.nil.cons e) = 0 := by
  refine (chμ_single e).trans ?_
  simp only [chainMu1, δ_qComplex, smul_zero]
  exact chainHom_zero

theorem fmap_single_zero {X Y : pt.op.Obj} (d : ℤ) (h : (0 : pt.op.Hom X Y) ∈ pt.op.homDeg X Y d) :
    fmap (Path.nil.cons (⟨d, ⟨0, h⟩⟩ : X ⟶ Y)) = 0 :=
  (congrArg chainHom (ρv_zero _)).trans chainHom_zero

/-- `μ²_Ch(F¹ a, F¹ b) = F¹(μ²_{opp}(a, b))`. -/
theorem chμ_FF {X Y Z : pt.op.Obj} (e₁ : X ⟶ Y) (e₂ : Y ⟶ Z) (h₁ h₂ h) :
    chμ.{0, 0} ((Path.nil.cons (⟨pathDeg (Path.nil.cons e₁) + 1 - ((Path.nil.cons e₁).length : ℤ),
      ⟨fmap (Path.nil.cons e₁), h₁⟩⟩ : @Quiver.Hom (chainComplexes.{0, 0} ℚ).Obj _ qComplex
        qComplex)).cons
      ⟨pathDeg (Path.nil.cons e₂) + 1 - ((Path.nil.cons e₂).length : ℤ),
        ⟨fmap (Path.nil.cons e₂), h₂⟩⟩) =
    fmap (Path.nil.cons (⟨pathDeg ((Path.nil.cons e₁).cons e₂) + 2 -
      (((Path.nil.cons e₁).cons e₂).length : ℤ), ⟨oppA.μ ((Path.nil.cons e₁).cons e₂), h⟩⟩ :
        X ⟶ Z)) := by
  refine (chμ_pair _ _).trans ?_
  refine (congrArg₂ (fun x y => chainHom (chainMu2 x y rfl)) (cochainOf_chainHom _ h₁)
    (cochainOf_chainHom _ h₂)).trans ?_
  change chainHom (chainMu2 (ρv (val e₁) _) (ρv (val e₂) _) rfl) =
    chainHom (ρv (g2 (vals ((Path.nil.cons e₁).cons e₂))) _)
  have hv : g2 (vals ((Path.nil.cons e₁).cons e₂)) = val e₁ * val e₂ := rfl
  rw [hv]
  simp only [chainMu2, ρv_comp]
  rw [chainHom_units_smul]
  by_cases hz : val e₁ * val e₂ = 0
  · rw [hz, ρv_zero, ρv_zero, chainHom_zero, smul_zero]
    exact chainHom_zero.symm
  · have h1 : e₁.1 = 0 := by
      by_contra hc; exact hz (by rw [val_eq_zero e₁ hc, zero_mul])
    have h2 : e₂.1 = 0 := by
      by_contra hc; exact hz (by rw [val_eq_zero e₂ hc, mul_zero])
    rw [show pathDeg (Path.nil.cons e₁) + 1 - ((Path.nil.cons e₁).length : ℤ) = 0 by
      simp [pathDeg, h1], Int.negOnePow_zero, Units.val_one, one_smul]
    exact chainHom_ρv_congr (by simp [pathDeg, h1, h2]) _

set_option maxHeartbeats 800000 in
theorem fmap_relation_le_two {X Y : pt.op.Obj} (t : Path X Y) (ht : t.length ≤ 2) :
    ((cuts (R := chainComplexes.{0, 0} ℚ) (φ := fun _ => qComplex)
      (fun p => ⟨_, fmap p, fmap_mem p⟩) t).map fun c =>
      chA.{0, 0}.μ (c.2.1.cons ⟨_, fmap c.2.2, fmap_mem c.2.2⟩)).sum =
    insertionSum (fun q => ⟨_, oppA.μ q, oppA.μ_mem q⟩) fmap t := by
  rcases t with _ | ⟨_ | ⟨_ | ⟨t, e₀⟩, e₁⟩, e₂⟩
  all_goals simp only [cuts, insertionSum, splits, List.flatMap_cons, List.flatMap_nil,
    List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, List.append_nil, List.cons_append,
    List.nil_append, List.map_append, List.sum_append, Path.comp_nil, Path.comp_cons,
    fmap_cons_cons, fmap_nil, smul_zero, add_zero, zero_add]
  all_goals try dsimp only [chA]
  · exact (chμ_zero_0 _ _ _ rfl).trans ((smul_zero (M := ℤ) _).symm.trans
      (congrArg _ (fmap_zero_entry Path.nil _ _ rfl Path.nil).symm))
  · rw [chμ_single_q, zero_add]
    exact (chμ_zero_0 _ _ _ rfl).trans ((smul_zero (M := ℤ) _).symm.trans
      (congrArg _ (fmap_zero_entry Path.nil _ _ rfl Path.nil).symm))
  · refine (congrArg₂ (· + ·) (chμ_zero_0 _ _ _ rfl) (congrArg₂ (· + ·) (chμ_zero_1 _ _ _ rfl _)
      (congrArg₂ (· + ·) (chμ_FF _ _ _ _ (oppA.μ_mem _)) (chμ_cons3 _ _ _ _)))).trans ?_
    rw [zero_add, zero_add, add_zero]
    exact (one_smul ℤ _).symm
  · simp at ht

/-- The A∞-functor `ℚ^opp → Ch`: the object `⊕ₙ ℚ[n]`, `F¹(a) = a · id`, `F^d = 0` for
`d ≠ 1`. -/
def regFunctor : AInfinityFunctor oppA chA.{0, 0} where
  obj _ := qComplex
  map := fmap
  map_mem := fmap_mem
  map_nil _ := rfl
  map_add := fmap_add
  map_smul := fmap_smul
  relation t := by
    by_cases h : t.length ≤ 2
    · exact fmap_relation_le_two t h
    · exact fmap_relation_ge_three t (by omega)

/-- A genuine A∞-module over the A∞-algebra `ℚ` (one object, `μ²` the product): `A^opp` is
`ℚ^opp`, `Ch` is the dg category of cochain complexes of `ℚ`-vector spaces with all A∞-relations
proved (`chA`), and the module is the free module `⊕ₙ ℚ[n]` with `ℚ` acting by multiplication
(Nadler–Zaslow, §2.2: an A∞-module is an A∞-functor `A^opp → Ch`). -/
def qModule : AInfinityModule.{0, 0, 0} mulA where
  opp := oppA
  isOpposite := oppA_isOpposite
  ch := chA
  isChainComplexes := chA_isChainComplexes
  functor := regFunctor

end module

end RT.Witnesses.CategoryTheory.Presentable.DGCategory.E2Algebra.Opposite
