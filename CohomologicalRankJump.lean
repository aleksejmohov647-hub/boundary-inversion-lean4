-- === [RANKJUMP-BLOCK 1A START: Ядро матричной алгебры и единое диадическое замыкание Z[1/2]] ===

/-!
# CohomologicalRankJump: Безусловный каскад `so(2^n - 2) -> sl(2^n - 2, Z[1/2]) -> u(2^n - 2, Z[1/2, i])`
Автономный верифицированный модуль на чистом ядре Lean 4 (`Init`, Zero-Mathlib, Zero-Sorry).
-/

namespace CliffordOdd.CohomologicalRankJump

abbrev Mat (m : Nat) := Fin m → Fin m → Int

def matAdd {m : Nat} (A B : Mat m) : Mat m := fun i j => A i j + B i j
def matSub {m : Nat} (A B : Mat m) : Mat m := fun i j => A i j - B i j
def matSmul {m : Nat} (c : Int) (A : Mat m) : Mat m := fun i j => c * A i j

def matMul {m : Nat} (A B : Mat m) : Mat m :=
  fun i j => Fin.foldl m (fun acc k => acc + A i k * B k j) 0

def matComm {m : Nat} (A B : Mat m) : Mat m :=
  matSub (matMul A B) (matMul B A)

def matTrace {m : Nat} (A : Mat m) : Int :=
  Fin.foldl m (fun acc k => acc + A k k) 0

def elemE {m : Nat} (u v : Fin m) : Mat m :=
  fun i j => if i = u ∧ j = v then 1 else 0

def elemSkew {m : Nat} (u v : Fin m) : Mat m := matSub (elemE u v) (elemE v u)
def elemSym  {m : Nat} (u v : Fin m) : Mat m := matAdd (elemE u v) (elemE v u)
def elemDiag {m : Nat} (u v : Fin m) : Mat m := matSub (elemE u u) (elemE v v)

/-- Единая диадическая оболочка Ли над `ℤ[1/2]`, устраняющая разрыв масштабов `2^k`. -/
inductive DyadicLieSpan {m : Nat} (Gen : Mat m → Prop) : Mat m → Prop where
  | of_gen {A : Mat m} : Gen A → DyadicLieSpan Gen A
  | add {A B : Mat m} :
      DyadicLieSpan Gen A → DyadicLieSpan Gen B → DyadicLieSpan Gen (matAdd A B)
  | smul (c : Int) {A : Mat m} :
      DyadicLieSpan Gen A → DyadicLieSpan Gen (matSmul c A)
  | comm {A B : Mat m} :
      DyadicLieSpan Gen A → DyadicLieSpan Gen B → DyadicLieSpan Gen (matComm A B)
  | div2 {A : Mat m} :
      DyadicLieSpan Gen (matSmul 2 A) → DyadicLieSpan Gen A

/-- Целевой индуктивный инвариант: полный базис Шевалле `sl(m, ℤ[1/2])` без внешних допущений. -/
def HasFullChevalleySpan {m : Nat} (Gen : Mat m → Prop) : Prop :=
  (∀ u v : Fin m, u ≠ v → DyadicLieSpan Gen (elemE u v)) ∧
  (∀ u v : Fin m, u ≠ v → DyadicLieSpan Gen (elemDiag u v)) ∧
  (∀ X : Mat m, DyadicLieSpan Gen X → matTrace X = 0)

-- === [RANKJUMP-BLOCK 1A END] ===
-- === [RANKJUMP-BLOCK 2 START: Линейность свёртки Fin.foldl и перестановка двойной суммы] ===

private theorem foldl_zero_int (m : Nat) (f : Fin m → Int) (hz : ∀ k : Fin m, f k = 0) :
    Fin.foldl m (fun acc k => acc + f k) 0 = 0 := by
  have gen : ∀ (lim : Nat) (hl : lim ≤ m),
      Fin.foldl lim (fun acc (k : Fin lim) => acc + f ⟨k.val, Nat.lt_of_lt_of_le k.isLt hl⟩) 0 = 0 := by
    intro lim; induction lim with
    | zero => intro _; rfl
    | succ d ih =>
      intro hl; rw [Fin.foldl_succ_last]; dsimp only [Fin.val_castSucc, Fin.val_last]
      rw [ih (Nat.le_of_succ_le hl), hz ⟨d, hl⟩, Int.zero_add]
  exact gen m (Nat.le_refl m)

private theorem foldl_add_int (m : Nat) (f g : Fin m → Int) :
    Fin.foldl m (fun acc k => acc + (f k + g k)) 0 =
      Fin.foldl m (fun acc k => acc + f k) 0 + Fin.foldl m (fun acc k => acc + g k) 0 := by
  have gen : ∀ (lim : Nat) (hl : lim ≤ m),
      Fin.foldl lim (fun acc (k : Fin lim) =>
        acc + (f ⟨k.val, Nat.lt_of_lt_of_le k.isLt hl⟩ + g ⟨k.val, Nat.lt_of_lt_of_le k.isLt hl⟩)) 0 =
      Fin.foldl lim (fun acc (k : Fin lim) => acc + f ⟨k.val, Nat.lt_of_lt_of_le k.isLt hl⟩) 0 +
      Fin.foldl lim (fun acc (k : Fin lim) => acc + g ⟨k.val, Nat.lt_of_lt_of_le k.isLt hl⟩) 0 := by
    intro lim; induction lim with
    | zero => intro _; rfl
    | succ d ih =>
      intro hl; rw [Fin.foldl_succ_last, Fin.foldl_succ_last, Fin.foldl_succ_last]
      dsimp only [Fin.val_castSucc, Fin.val_last]
      rw [ih (Nat.le_of_succ_le hl)]; omega
  exact gen m (Nat.le_refl m)

private theorem foldl_sub_int (m : Nat) (f g : Fin m → Int) :
    Fin.foldl m (fun acc k => acc + (f k - g k)) 0 =
      Fin.foldl m (fun acc k => acc + f k) 0 - Fin.foldl m (fun acc k => acc + g k) 0 := by
  have gen : ∀ (lim : Nat) (hl : lim ≤ m),
      Fin.foldl lim (fun acc (k : Fin lim) =>
        acc + (f ⟨k.val, Nat.lt_of_lt_of_le k.isLt hl⟩ - g ⟨k.val, Nat.lt_of_lt_of_le k.isLt hl⟩)) 0 =
      Fin.foldl lim (fun acc (k : Fin lim) => acc + f ⟨k.val, Nat.lt_of_lt_of_le k.isLt hl⟩) 0 -
      Fin.foldl lim (fun acc (k : Fin lim) => acc + g ⟨k.val, Nat.lt_of_lt_of_le k.isLt hl⟩) 0 := by
    intro lim; induction lim with
    | zero => intro _; rfl
    | succ d ih =>
      intro hl; rw [Fin.foldl_succ_last, Fin.foldl_succ_last, Fin.foldl_succ_last]
      dsimp only [Fin.val_castSucc, Fin.val_last]
      rw [ih (Nat.le_of_succ_le hl)]; omega
  exact gen m (Nat.le_refl m)

private theorem foldl_comm_2d (m : Nat) (f : Fin m → Fin m → Int) :
    Fin.foldl m (fun acc i => acc + Fin.foldl m (fun acc₂ j => acc₂ + f i j) 0) 0 =
      Fin.foldl m (fun acc j => acc + Fin.foldl m (fun acc₁ i => acc₁ + f i j) 0) 0 := by
  have gen : ∀ (limJ : Nat) (hlJ : limJ ≤ m),
      Fin.foldl m (fun acc i => acc + Fin.foldl limJ (fun acc₂ (j : Fin limJ) =>
        acc₂ + f i ⟨j.val, Nat.lt_of_lt_of_le j.isLt hlJ⟩) 0) 0 =
      Fin.foldl limJ (fun acc (j : Fin limJ) =>
        acc + Fin.foldl m (fun acc₁ i => acc₁ + f i ⟨j.val, Nat.lt_of_lt_of_le j.isLt hlJ⟩) 0) 0 := by
    intro limJ; induction limJ with
    | zero => intro _; exact foldl_zero_int m (fun _ => 0) (fun _ => rfl)
    | succ d ih =>
      intro hlJ; rw [Fin.foldl_succ_last]; dsimp only [Fin.val_castSucc, Fin.val_last]
      have hbody : (fun acc i => acc + Fin.foldl (d + 1) (fun acc₂ (j : Fin (d + 1)) =>
          acc₂ + f i ⟨j.val, Nat.lt_of_lt_of_le j.isLt hlJ⟩) 0) =
        (fun acc i => acc + (Fin.foldl d (fun acc₂ (j : Fin d) =>
          acc₂ + f i ⟨j.val, Nat.lt_of_lt_of_le j.isLt (Nat.le_of_succ_le hlJ)⟩) 0 + f i ⟨d, hlJ⟩)) := by
        funext acc i; rw [Fin.foldl_succ_last]; dsimp only [Fin.val_castSucc, Fin.val_last]
      rw [hbody, foldl_add_int m _ _, ih (Nat.le_of_succ_le hlJ)]
  exact gen m (Nat.le_refl m)

-- === [RANKJUMP-BLOCK 2 END] ===
-- === [RANKJUMP-BLOCK 3 START: Бесследовость коммутатора и диадической оболочки] ===

theorem matTrace_add {m : Nat} (A B : Mat m) :
    matTrace (matAdd A B) = matTrace A + matTrace B :=
  foldl_add_int m (fun k => A k k) (fun k => B k k)

theorem matTrace_smul {m : Nat} (c : Int) (A : Mat m) :
    matTrace (matSmul c A) = c * matTrace A := by
  have gen : ∀ (lim : Nat) (hl : lim ≤ m),
      Fin.foldl lim (fun acc (k : Fin lim) =>
        acc + matSmul c A ⟨k.val, Nat.lt_of_lt_of_le k.isLt hl⟩ ⟨k.val, Nat.lt_of_lt_of_le k.isLt hl⟩) 0 =
      c * Fin.foldl lim (fun acc (k : Fin lim) =>
        acc + A ⟨k.val, Nat.lt_of_lt_of_le k.isLt hl⟩ ⟨k.val, Nat.lt_of_lt_of_le k.isLt hl⟩) 0 := by
    intro lim; induction lim with
    | zero => intro _; exact (Int.mul_zero c).symm
    | succ d ih =>
      intro hl; rw [Fin.foldl_succ_last, Fin.foldl_succ_last]
      dsimp only [Fin.val_castSucc, Fin.val_last]
      rw [ih (Nat.le_of_succ_le hl)]; exact (Int.mul_add c _ _).symm
  exact gen m (Nat.le_refl m)

theorem matTrace_comm_zero {m : Nat} (A B : Mat m) :
    matTrace (matComm A B) = 0 := by
  dsimp only [matComm, matTrace, matSub, matMul]
  rw [foldl_sub_int, foldl_comm_2d m (fun i k => A i k * B k i)]
  have hfn : (fun acc k => acc + Fin.foldl m (fun acc₁ i => acc₁ + A i k * B k i) 0) =
      (fun acc k => acc + Fin.foldl m (fun acc₁ i => acc₁ + B k i * A i k) 0) := by
    funext acc k
    refine congrArg (fun fn => acc + Fin.foldl m fn 0) ?_
    funext acc₁ i
    exact congrArg (acc₁ + ·) (Int.mul_comm (A i k) (B k i))
  rw [hfn, Int.sub_self]

/-- Инвариант бесследовости для всей диадической оболочки Ли `DyadicLieSpan Gen` (включая `div2`). -/
theorem trace_zero_of_dyadicLieSpan {m : Nat} {Gen : Mat m → Prop}
    (hgen : ∀ G : Mat m, Gen G → matTrace G = 0)
    {X : Mat m} (hX : DyadicLieSpan Gen X) :
    matTrace X = 0 := by
  induction hX with
  | of_gen hg => exact hgen _ hg
  | add _ _ ihA ihB => rw [matTrace_add, ihA, ihB, Int.add_zero]
  | smul c _ ihA => rw [matTrace_smul, ihA, Int.mul_zero]
  | comm _ _ => exact matTrace_comm_zero _ _
  | div2 _ ih =>
    rw [matTrace_smul] at ih
    change (2 : Int) * matTrace _ = 0 at ih
    omega

-- === [RANKJUMP-BLOCK 3 END] ===
-- === [RANKJUMP-BLOCK 4 START: Алгебра матричных единиц elemE и умножение справа/слева] ===

private theorem foldl_single_int (m : Nat) (f : Fin m → Int) (k₀ : Fin m)
    (hz : ∀ k : Fin m, k ≠ k₀ → f k = 0) :
    Fin.foldl m (fun acc k => acc + f k) 0 = f k₀ := by
  have gen : ∀ (lim : Nat) (hl : lim ≤ m),
      Fin.foldl lim (fun acc (k : Fin lim) => acc + f ⟨k.val, Nat.lt_of_lt_of_le k.isLt hl⟩) 0 =
      if h : k₀.val < lim then f k₀ else 0 := by
    intro lim; induction lim with
    | zero => intro _; rw [dite_eq_right (Nat.not_lt_zero k₀.val)]; rfl
    | succ d ih =>
      intro hl; rw [Fin.foldl_succ_last]; dsimp only [Fin.val_castSucc, Fin.val_last]
      rw [ih (Nat.le_of_succ_le hl)]
      by_cases hlast : d = k₀.val
      · have hk : (⟨d, hl⟩ : Fin m) = k₀ := Fin.ext hlast
        rw [dite_eq_right (by omega), dite_eq_left (by omega), Int.zero_add, hk]
      · have hne : (⟨d, hl⟩ : Fin m) ≠ k₀ := fun h => hlast (congrArg Fin.val h)
        rw [hz ⟨d, hl⟩ hne, Int.add_zero]
        by_cases hp : k₀.val < d
        · rw [dite_eq_left hp, dite_eq_left (by omega)]
        · rw [dite_eq_right hp, dite_eq_right (by omega)]
  have hres := gen m (Nat.le_refl m)
  rw [dite_eq_left k₀.isLt] at hres; exact hres

theorem matMul_elemE_left {m : Nat} (u v : Fin m) (B : Mat m) (i j : Fin m) :
    matMul (elemE u v) B i j = if i = u then B v j else 0 := by
  dsimp only [matMul, elemE]
  by_cases hiu : i = u
  · rw [ite_eq_left hiu, foldl_single_int m _ v (fun k hkv => by
      by_cases h : i = u ∧ k = v
      · exact absurd h.2 hkv
      · rw [ite_eq_right h, Int.zero_mul]), ite_eq_left ⟨hiu, rfl⟩, Int.one_mul]
  · rw [ite_eq_right hiu]; apply foldl_zero_int; intro k
    by_cases h : i = u ∧ k = v
    · exact absurd h.1 hiu
    · rw [ite_eq_right h, Int.zero_mul]

theorem matMul_elemE_right {m : Nat} (A : Mat m) (u v : Fin m) (i j : Fin m) :
    matMul A (elemE u v) i j = if j = v then A i u else 0 := by
  dsimp only [matMul, elemE]
  by_cases hjv : j = v
  · rw [ite_eq_left hjv, foldl_single_int m _ u (fun k hku => by
      by_cases h : k = u ∧ j = v
      · exact absurd h.1 hku
      · rw [ite_eq_right h, Int.mul_zero]), ite_eq_left ⟨rfl, hjv⟩, Int.mul_one]
  · rw [ite_eq_right hjv]; apply foldl_zero_int; intro k
    by_cases h : k = u ∧ j = v
    · exact absurd h.2 hjv
    · rw [ite_eq_right h, Int.mul_zero]

theorem matMul_elemE_eq {m : Nat} (a b d : Fin m) :
    matMul (elemE a b) (elemE b d) = elemE a d := by
  funext i j; rw [matMul_elemE_left]; dsimp only [elemE]
  by_cases hia : i = a
  · rw [ite_eq_left hia]; by_cases hjd : j = d
    · rw [ite_eq_left ⟨rfl, hjd⟩, ite_eq_left ⟨hia, hjd⟩]
    · have h1 : ¬(b = b ∧ j = d) := fun h => hjd h.2
      have h2 : ¬(i = a ∧ j = d) := fun h => hjd h.2
      rw [ite_eq_right h1, ite_eq_right h2]
  · rw [ite_eq_right hia, ite_eq_right (fun h : i = a ∧ j = d => hia h.1)]

theorem matMul_elemE_ne {m : Nat} (a b c d : Fin m) (hbc : b ≠ c) :
    matMul (elemE a b) (elemE c d) = fun _ _ => (0 : Int) := by
  funext i j; rw [matMul_elemE_left]; dsimp only [elemE]
  by_cases hia : i = a
  · rw [ite_eq_left hia, ite_eq_right (fun h : b = c ∧ j = d => hbc h.1)]
  · rw [ite_eq_right hia]

-- === [RANKJUMP-BLOCK 4 END] ===
-- === [RANKJUMP-BLOCK 5 START: Билинейность умножения и точные коммутаторы рёбер] ===

theorem matMul_add_left {m : Nat} (A B C : Mat m) :
    matMul (matAdd A B) C = matAdd (matMul A C) (matMul B C) := by
  funext i j; dsimp only [matMul, matAdd]
  have hfn : (fun acc k => acc + (A i k + B i k) * C k j) =
      (fun acc k => acc + (A i k * C k j + B i k * C k j)) := by
    funext acc k; rw [Int.add_mul]
  rw [hfn, foldl_add_int m (fun k => A i k * C k j) (fun k => B i k * C k j)]

theorem matMul_sub_left {m : Nat} (A B C : Mat m) :
    matMul (matSub A B) C = matSub (matMul A C) (matMul B C) := by
  funext i j; dsimp only [matMul, matSub]
  have hfn : (fun acc k => acc + (A i k - B i k) * C k j) =
      (fun acc k => acc + (A i k * C k j - B i k * C k j)) := by
    funext acc k; rw [Int.sub_mul]
  rw [hfn, foldl_sub_int m (fun k => A i k * C k j) (fun k => B i k * C k j)]

theorem matMul_add_right {m : Nat} (A B C : Mat m) :
    matMul A (matAdd B C) = matAdd (matMul A B) (matMul A C) := by
  funext i j; dsimp only [matMul, matAdd]
  have hfn : (fun acc k => acc + A i k * (B k j + C k j)) =
      (fun acc k => acc + (A i k * B k j + A i k * C k j)) := by
    funext acc k; rw [Int.mul_add]
  rw [hfn, foldl_add_int m (fun k => A i k * B k j) (fun k => A i k * C k j)]

theorem matMul_sub_right {m : Nat} (A B C : Mat m) :
    matMul A (matSub B C) = matSub (matMul A B) (matMul A C) := by
  funext i j; dsimp only [matMul, matSub]
  have hfn : (fun acc k => acc + A i k * (B k j - C k j)) =
      (fun acc k => acc + (A i k * B k j - A i k * C k j)) := by
    funext acc k; rw [Int.mul_sub]
  rw [hfn, foldl_sub_int m (fun k => A i k * B k j) (fun k => A i k * C k j)]

theorem comm_elemSkew_chain {m : Nat} (a b c : Fin m)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    matComm (elemSkew a b) (elemSkew b c) = elemSkew a c := by
  dsimp only [matComm, elemSkew]
  rw [matMul_sub_left (elemE a b) (elemE b a), matMul_sub_right (elemE a b),
      matMul_sub_right (elemE b a), matMul_sub_left (elemE b c) (elemE c b),
      matMul_sub_right (elemE b c), matMul_sub_right (elemE c b),
      matMul_elemE_eq a b c, matMul_elemE_ne a b c b hbc,
      matMul_elemE_ne b a b c hab, matMul_elemE_ne b a c b hac,
      matMul_elemE_ne b c a b hac.symm, matMul_elemE_ne b c b a hbc.symm,
      matMul_elemE_ne c b a b hab.symm, matMul_elemE_eq c b a]
  funext i j; dsimp only [matSub]; omega

theorem comm_elemSym_elemSkew {m : Nat} (a b c : Fin m)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    matComm (elemSym a b) (elemSkew b c) = elemSym a c := by
  dsimp only [matComm, elemSym, elemSkew]
  rw [matMul_add_left (elemE a b) (elemE b a), matMul_sub_right (elemE a b),
      matMul_sub_right (elemE b a), matMul_sub_left (elemE b c) (elemE c b),
      matMul_add_right (elemE b c), matMul_add_right (elemE c b),
      matMul_elemE_eq a b c, matMul_elemE_ne a b c b hbc,
      matMul_elemE_ne b a b c hab, matMul_elemE_ne b a c b hac,
      matMul_elemE_ne b c a b hac.symm, matMul_elemE_ne b c b a hbc.symm,
      matMul_elemE_ne c b a b hab.symm, matMul_elemE_eq c b a]
  funext i j; dsimp only [matAdd, matSub]; omega

-- === [RANKJUMP-BLOCK 5 END] ===

-- === [RANKJUMP-BLOCK 6 START: Тор Картана, комбинаторы графа и транзитивность Шевалле] ===

theorem elemSym_symm {m : Nat} (u v : Fin m) : elemSym u v = elemSym v u := by
  funext i j; dsimp only [elemSym, matAdd]; omega

theorem comm_elemSym_elemSkew_diag {m : Nat} (u v : Fin m) (huv : u ≠ v) :
    matComm (elemSym u v) (elemSkew u v) = matSmul (-2) (elemDiag u v) := by
  dsimp only [matComm, elemSym, elemSkew]
  rw [matMul_add_left (elemE u v) (elemE v u), matMul_sub_right (elemE u v),
      matMul_sub_right (elemE v u), matMul_sub_left (elemE u v) (elemE v u),
      matMul_add_right (elemE u v), matMul_add_right (elemE v u),
      matMul_elemE_ne u v u v huv.symm, matMul_elemE_eq u v u,
      matMul_elemE_eq v u v, matMul_elemE_ne v u v u huv]
  funext i j; dsimp only [matAdd, matSub, matSmul, elemDiag]; omega

def DyadicSkewReach {m : Nat} (Gen : Mat m → Prop) (u v : Fin m) : Prop :=
  DyadicLieSpan Gen (elemSkew u v)

theorem dyadic_reach_refl {m : Nat} {Gen : Mat m → Prop} (hne : ∃ G, Gen G) (u : Fin m) :
    DyadicSkewReach Gen u u := by
  obtain ⟨G, hG⟩ := hne
  have h0 : elemSkew u u = matAdd G (matSmul (-1) G) := by
    funext i j; dsimp only [elemSkew, matSub, matAdd, matSmul]; omega
  dsimp only [DyadicSkewReach]; rw [h0]
  exact DyadicLieSpan.add (DyadicLieSpan.of_gen hG) (DyadicLieSpan.smul (-1) (DyadicLieSpan.of_gen hG))

theorem dyadic_reach_symm {m : Nat} {Gen : Mat m → Prop} {u v : Fin m}
    (h : DyadicSkewReach Gen u v) : DyadicSkewReach Gen v u := by
  have hflip : matSmul (-1) (elemSkew u v) = elemSkew v u := by
    funext i j; dsimp only [matSmul, elemSkew, matSub]; omega
  dsimp only [DyadicSkewReach]; rw [← hflip]; exact DyadicLieSpan.smul (-1) h

theorem dyadic_reach_trans {m : Nat} {Gen : Mat m → Prop} (hne : ∃ G, Gen G) {u v w : Fin m}
    (huv : DyadicSkewReach Gen u v) (hvw : DyadicSkewReach Gen v w) :
    DyadicSkewReach Gen u w := by
  by_cases huw : u = w
  · rw [huw]; exact dyadic_reach_refl hne w
  by_cases huv_eq : u = v
  · rw [huv_eq]; exact hvw
  by_cases hvw_eq : v = w
  · rw [← hvw_eq]; exact huv
  have hc := DyadicLieSpan.comm huv hvw
  rw [comm_elemSkew_chain u v w huv_eq huw hvw_eq] at hc; exact hc

theorem cartan_full_expansion {m : Nat} {Gen : Mat m → Prop}
    (hconn : ∀ u v : Fin m, DyadicSkewReach Gen u v)
    (u₀ v₀ : Fin m) (hne₀ : u₀ ≠ v₀) (hsym₀ : DyadicLieSpan Gen (elemSym u₀ v₀)) :
    (∀ u v : Fin m, u ≠ v → DyadicLieSpan Gen (elemE u v)) ∧
    (∀ u v : Fin m, u ≠ v → DyadicLieSpan Gen (elemDiag u v)) := by
  have hstep1 : ∀ w : Fin m, w ≠ u₀ → DyadicLieSpan Gen (elemSym u₀ w) := by
    intro w hwu₀
    by_cases hwv₀ : w = v₀
    · rw [hwv₀]; exact hsym₀
    · have hc := DyadicLieSpan.comm hsym₀ (hconn v₀ w)
      rw [comm_elemSym_elemSkew u₀ v₀ w hne₀ (Ne.symm hwu₀) (Ne.symm hwv₀)] at hc; exact hc
  have hsym_all : ∀ u v : Fin m, u ≠ v → DyadicLieSpan Gen (elemSym u v) := by
    intro u v huv
    by_cases huu₀ : u = u₀
    · rw [huu₀] at huv; rw [huu₀]; exact hstep1 v (Ne.symm huv)
    · have h1 : DyadicLieSpan Gen (elemSym u u₀) := by rw [elemSym_symm]; exact hstep1 u huu₀
      by_cases hvu₀ : v = u₀
      · rw [hvu₀]; exact h1
      · have hc := DyadicLieSpan.comm h1 (hconn u₀ v)
        rw [comm_elemSym_elemSkew u u₀ v huu₀ huv (Ne.symm hvu₀)] at hc; exact hc
  refine ⟨fun u v huv => ?_, fun u v huv => ?_⟩
  · have hsum := DyadicLieSpan.add (hsym_all u v huv) (hconn u v)
    have h2e : matAdd (elemSym u v) (elemSkew u v) = matSmul 2 (elemE u v) := by
      funext i j; dsimp only [matAdd, elemSym, elemSkew, matSub, matSmul]; omega
    rw [h2e] at hsum; exact DyadicLieSpan.div2 hsum
  · have hc := DyadicLieSpan.comm (hsym_all u v huv) (hconn u v)
    rw [comm_elemSym_elemSkew_diag u v huv] at hc
    have hpos : matSmul (-1) (matSmul (-2) (elemDiag u v)) = matSmul 2 (elemDiag u v) := by
      funext i j; dsimp only [matSmul]; omega
    have hc2 := DyadicLieSpan.smul (-1) hc
    rw [hpos] at hc2; exact DyadicLieSpan.div2 hc2

-- === [RANKJUMP-BLOCK 6 END] ===
-- === [RANKJUMP-BLOCK 7 START: Выколотый куб, сжатые сдвиги и коцепь Фазы III] ===

abbrev CubeIdx (n : Nat) := Fin (2 ^ n)
def workDim (n : Nat) : Nat := 2 ^ n - 2
abbrev WorkIdx (n : Nat) := Fin (workDim n)
abbrev Cochain2 (n : Nat) := CubeIdx n → CubeIdx n → Int

private theorem one_shiftLeft_lt_two_pow {a n : Nat} (ha : a < n) : 1 <<< a < 2 ^ n := by
  rw [Nat.shiftLeft_eq, Nat.one_mul]
  exact Nat.pow_lt_pow_right (by omega) ha

def basisCubeIdx {n : Nat} (a : Fin n) : CubeIdx n :=
  ⟨1 <<< a.val, one_shiftLeft_lt_two_pow a.isLt⟩

def workToCubeIdx {n : Nat} (j : WorkIdx n) : CubeIdx n :=
  ⟨j.val + 1, by have hj := j.isLt; dsimp only [workDim] at hj; omega⟩

def compressedL {n : Nat} (F : Cochain2 n) (a : Fin n) : Mat (workDim n) :=
  fun i j =>
    if ((1 <<< a.val) ^^^ (j.val + 1)) = i.val + 1 then
      F (basisCubeIdx a) (workToCubeIdx j)
    else 0

def compressedR {n : Nat} (F : Cochain2 n) (b : Fin n) : Mat (workDim n) :=
  fun i j =>
    if ((j.val + 1) ^^^ (1 <<< b.val)) = i.val + 1 then
      F (workToCubeIdx j) (basisCubeIdx b)
    else 0

inductive CompressedGen {n : Nat} (F : Cochain2 n) : Mat (workDim n) → Prop where
  | left (a : Fin n) : CompressedGen F (compressedL F a)
  | right (b : Fin n) : CompressedGen F (compressedR F b)

theorem compressedGen_nonempty {n : Nat} (hn : 1 ≤ n) (F : Cochain2 n) :
    ∃ G : Mat (workDim n), CompressedGen F G :=
  ⟨compressedL F ⟨0, hn⟩, CompressedGen.left ⟨0, hn⟩⟩

/-- Коцепь Фазы III (`ε = 1`): `T_{2,1}(x, y) = (-1)^{x_0 y_0 ⊕ x_0 y_1 y_2}`. -/
def slTwistCochain (n : Nat) : Cochain2 n :=
  fun x y =>
    let b0 := (x.val &&& 1) &&& (y.val &&& 1)
    let b1 := (x.val &&& 1) &&& ((y.val >>> 1) &&& 1) &&& ((y.val >>> 2) &&& 1)
    if (b0 ^^^ b1) = 1 then -1 else 1

-- === [RANKJUMP-BLOCK 7 END] ===
-- === [RANKJUMP-BLOCK 8 START: Бесследовость сжатых генераторов и оболочки Ли] ===

private theorem shiftLeft_xor_ne_self (a x : Nat) : ((1 <<< a) ^^^ x) ≠ x := by
  intro h
  have h1 : ((1 <<< a) ^^^ x) ^^^ x = x ^^^ x := congrArg (· ^^^ x) h
  rw [Nat.xor_assoc, Nat.xor_self, Nat.xor_zero] at h1
  rw [Nat.shiftLeft_eq, Nat.one_mul] at h1
  have hpos : 0 < 2 ^ a := Nat.two_pow_pos a
  omega

theorem trace_compressedL_zero {n : Nat} (F : Cochain2 n) (a : Fin n) :
    matTrace (compressedL F a) = 0 := by
  dsimp only [matTrace]
  apply foldl_zero_int; intro k
  dsimp only [compressedL]
  exact ite_eq_right (shiftLeft_xor_ne_self a.val (k.val + 1))

theorem trace_compressedR_zero {n : Nat} (F : Cochain2 n) (b : Fin n) :
    matTrace (compressedR F b) = 0 := by
  dsimp only [matTrace]
  apply foldl_zero_int; intro k
  dsimp only [compressedR]
  exact ite_eq_right (fun h => shiftLeft_xor_ne_self b.val (k.val + 1)
    ((Nat.xor_comm (1 <<< b.val) (k.val + 1)).trans h))

/-- Любой оператор в диадической оболочке сжатой алгебры Клиффорда имеет нулевой след (`⊆ sl(2^n - 2)`). -/
theorem trace_zero_of_compressed_span {n : Nat} (F : Cochain2 n)
    {X : Mat (workDim n)} (hX : DyadicLieSpan (CompressedGen F) X) :
    matTrace X = 0 := by
  refine trace_zero_of_dyadicLieSpan (fun G hG => ?_) hX
  cases hG with
  | left a => exact trace_compressedL_zero F a
  | right b => exact trace_compressedR_zero F b

-- === [RANKJUMP-BLOCK 8 END] ===
-- === [RANKJUMP-BLOCK 9 START: Вложение слоёв W_n -> W_{n+1} и побитовая локализация] ===

private theorem two_pow_lt_two_pow_succ (n : Nat) : 2 ^ n < 2 ^ (n + 1) := by
  rw [Nat.pow_succ]; have hp := Nat.two_pow_pos n; omega

def embedLower {n : Nat} (u : WorkIdx n) : WorkIdx (n + 1) :=
  ⟨u.val, by have hu := u.isLt; dsimp only [workDim] at hu ⊢; have hp := two_pow_lt_two_pow_succ n; omega⟩

def embedUpper {n : Nat} (u : WorkIdx n) : WorkIdx (n + 1) :=
  ⟨u.val + 2 ^ n, by have hu := u.isLt; dsimp only [workDim] at hu ⊢; have hp := Nat.two_pow_pos n; rw [Nat.pow_succ]; omega⟩

def eqLowIdx (n : Nat) (hn : 0 < n) : WorkIdx (n + 1) :=
  ⟨2 ^ n - 2, by have hp : 2 ≤ 2 ^ n := Nat.pow_le_pow_right (by decide : 1 ≤ 2) hn; dsimp only [workDim]; rw [Nat.pow_succ]; omega⟩

def eqHighIdx (n : Nat) (hn : 0 < n) : WorkIdx (n + 1) :=
  ⟨2 ^ n - 1, by have hp : 2 ≤ 2 ^ n := Nat.pow_le_pow_right (by decide : 1 ≤ 2) hn; dsimp only [workDim]; rw [Nat.pow_succ]; omega⟩

theorem embedLower_ne_embedUpper {n : Nat} (u v : WorkIdx n) : embedLower u ≠ embedUpper v := by
  intro h; have hv := congrArg Fin.val h; dsimp only [embedLower, embedUpper] at hv
  have hu := u.isLt; dsimp only [workDim] at hu; omega

theorem embedLower_inj {n : Nat} {u v : WorkIdx n} (h : embedLower u = embedLower v) : u = v := by
  have hv := congrArg Fin.val h; dsimp only [embedLower] at hv; exact Fin.ext hv

theorem embedUpper_inj {n : Nat} {u v : WorkIdx n} (h : embedUpper u = embedUpper v) : u = v := by
  have hv := congrArg Fin.val h; dsimp only [embedUpper] at hv; exact Fin.ext (by omega)

private theorem two_pow_add_of_lt {k n : Nat} (hkn : k < n) : ∃ d : Nat, 2 ^ n = 2 ^ k * (2 * 2 ^ d) := by
  obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_lt hkn; refine ⟨d, ?_⟩
  rw [hd, Nat.add_assoc, Nat.pow_add, Nat.pow_succ, Nat.mul_comm (2 ^ d) 2]

theorem add_two_pow_eq_xor {n y : Nat} (hy : y < 2 ^ n) : y + 2 ^ n = y ^^^ 2 ^ n := by
  apply Nat.eq_of_testBit_eq; intro k; rw [Nat.testBit_xor]
  by_cases hkn : k < n
  · obtain ⟨d, hmul⟩ := two_pow_add_of_lt hkn
    have h2 : (2 ^ n).testBit k = false := by
      rw [Nat.testBit_eq_decide_div_mod_eq, hmul, Nat.mul_div_cancel_left _ (Nat.two_pow_pos k), Nat.mul_mod_right]; rfl
    have hdiv : (y + 2 ^ n) / 2 ^ k = 2 * 2 ^ d + y / 2 ^ k := by rw [Nat.add_comm, hmul, Nat.mul_add_div (Nat.two_pow_pos k)]
    have hmod : ((y + 2 ^ n) / 2 ^ k) % 2 = (y / 2 ^ k) % 2 := by rw [hdiv, Nat.mul_add_mod_self_left]
    rw [h2, Bool.xor_false, Nat.testBit_eq_decide_div_mod_eq, Nat.testBit_eq_decide_div_mod_eq, hmod]
  · have hge : n ≤ k := by omega
    have hyk : y.testBit k = false := by
      have hpow_le : 2 ^ n ≤ 2 ^ k := Nat.pow_le_pow_right (by decide : 1 ≤ 2) hge
      rw [Nat.testBit_eq_decide_div_mod_eq, Nat.div_eq_of_lt (by omega)]; rfl
    rw [hyk, Bool.false_xor, Nat.testBit_eq_decide_div_mod_eq, Nat.testBit_eq_decide_div_mod_eq]
    rcases Nat.eq_or_lt_of_le hge with rfl | hlt
    · rw [Nat.add_div_right _ (Nat.two_pow_pos n), Nat.div_self (Nat.two_pow_pos n), Nat.div_eq_of_lt hy, Nat.zero_add]
    · have hpow_lt : 2 ^ n < 2 ^ k := Nat.pow_lt_pow_right (by decide : 1 < 2) hlt
      have h2n_le : 2 ^ n + 2 ^ n ≤ 2 ^ k := by
        have hsucc : 2 ^ (n + 1) ≤ 2 ^ k := Nat.pow_le_pow_right (by decide : 1 ≤ 2) hlt
        rw [Nat.pow_succ, Nat.mul_two] at hsucc; exact hsucc
      rw [Nat.div_eq_of_lt (by omega : y + 2 ^ n < 2 ^ k), Nat.div_eq_of_lt hpow_lt]

theorem xor_add_two_pow_of_lt {a n y : Nat} (ha : a < n) (hy : y < 2 ^ n) :
    (1 <<< a) ^^^ (y + 2 ^ n) = ((1 <<< a) ^^^ y) + 2 ^ n := by
  have hea : 1 <<< a < 2 ^ n := one_shiftLeft_lt_two_pow ha
  have hxor_lt : (1 <<< a) ^^^ y < 2 ^ n := Nat.xor_lt_two_pow hea hy
  rw [add_two_pow_eq_xor hy, add_two_pow_eq_xor hxor_lt, Nat.xor_assoc]

-- === [RANKJUMP-BLOCK 9 END] ===
-- === [RANKJUMP-BLOCK 10 START: Редукция коцепи Фазы III на полукубах W_{n+1}] ===

private theorem shiftRight_add_two_pow_of_lt {s n : Nat} (hs : s < n) (y : Nat) :
    (y + 2 ^ n) >>> s = (y >>> s) + 2 ^ (n - s) := by
  obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_lt hs
  have hsub : n - s = d + 1 := by omega
  have hmul : 2 ^ n = 2 ^ s * 2 ^ (d + 1) := by rw [hd, Nat.add_assoc, Nat.pow_add]
  rw [Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow, hsub, Nat.add_comm y (2 ^ n),
      hmul, Nat.mul_add_div (Nat.two_pow_pos s), Nat.add_comm]

private theorem and_one_add_two_pow_succ (z d : Nat) :
    (z + 2 ^ (d + 1)) &&& 1 = z &&& 1 := by
  apply Nat.eq_of_testBit_eq; intro k; rw [Nat.testBit_and, Nat.testBit_and]
  cases k with
  | zero =>
    rw [Nat.testBit_zero, Nat.testBit_zero]
    have h1 : decide ((1 : Nat) % 2 = 1) = true := by decide
    rw [h1, Bool.and_true, Bool.and_true, Nat.add_comm z (2 ^ (d + 1)), Nat.pow_succ,
        Nat.mul_comm (2 ^ d) 2, Nat.mul_add_mod_self_left 2 (2 ^ d) z, Nat.testBit_zero]
  | succ m =>
    have hlt : 1 < 2 ^ (m + 1) := Nat.lt_of_lt_of_le (by decide : 1 < 2)
      (Nat.pow_le_pow_right (by decide : 1 ≤ 2) (by omega : 1 ≤ m + 1))
    have h1 : (1 : Nat).testBit (m + 1) = false := by
      rw [Nat.testBit_eq_decide_div_mod_eq, Nat.div_eq_of_lt hlt]; rfl
    rw [h1, Bool.and_false, Bool.and_false]

theorem slTwistCochain_upper_right {n : Nat} (hn : 4 ≤ n) (x y : Nat)
    (hx : x < 2 ^ n) (hy : y < 2 ^ n) :
    slTwistCochain (n + 1) ⟨x, by have := Nat.two_pow_pos n; rw [Nat.pow_succ]; omega⟩
      ⟨y + 2 ^ n, by have := Nat.two_pow_pos n; rw [Nat.pow_succ]; omega⟩ =
    slTwistCochain n ⟨x, hx⟩ ⟨y, hy⟩ := by
  dsimp only [slTwistCochain]
  have hn1 : 1 < n := by omega
  have hn2 : 2 < n := by omega
  have hb0 : (y + 2 ^ n) &&& 1 = y &&& 1 := by
    have hsub0 : n = (n - 1) + 1 := by omega
    rw [hsub0]; exact and_one_add_two_pow_succ y (n - 1)
  have hb1 : ((y + 2 ^ n) >>> 1) &&& 1 = (y >>> 1) &&& 1 := by
    rw [shiftRight_add_two_pow_of_lt hn1 y]
    have hsub1 : n - 1 = (n - 2) + 1 := by omega
    rw [hsub1]; exact and_one_add_two_pow_succ (y >>> 1) (n - 2)
  have hb2 : ((y + 2 ^ n) >>> 2) &&& 1 = (y >>> 2) &&& 1 := by
    rw [shiftRight_add_two_pow_of_lt hn2 y]
    have hsub2 : n - 2 = (n - 3) + 1 := by omega
    rw [hsub2]; exact and_one_add_two_pow_succ (y >>> 2) (n - 3)
  rw [hb0, hb1, hb2]

theorem slTwistCochain_upper_left {n : Nat} (hn : 1 ≤ n) (x y : Nat)
    (hx : x < 2 ^ n) (hy : y < 2 ^ n) :
    slTwistCochain (n + 1)
      ⟨x + 2 ^ n, by have := Nat.two_pow_pos n; rw [Nat.pow_succ]; omega⟩
      ⟨y, by have := Nat.two_pow_pos n; rw [Nat.pow_succ]; omega⟩ =
    slTwistCochain n ⟨x, hx⟩ ⟨y, hy⟩ := by
  dsimp only [slTwistCochain]
  have hsub : n = (n - 1) + 1 := by omega
  have hb0 : (x + 2 ^ n) &&& 1 = x &&& 1 := by
    rw [hsub]; exact and_one_add_two_pow_succ x (n - 1)
  rw [hb0]

-- === [RANKJUMP-BLOCK 10 END] ===
-- === [RANKJUMP-BLOCK 11 START: Блочная редукция L_a и R_b на полукубах для T_{2,1}] ===

theorem sl_compressedL_lower_eq {n : Nat} (a : Fin n) (i j : WorkIdx n) :
    let a' : Fin (n + 1) := ⟨a.val, Nat.lt_succ_of_lt a.isLt⟩
    compressedL (slTwistCochain (n + 1)) a' (embedLower i) (embedLower j) =
      compressedL (slTwistCochain n) a i j := by
  intro a'
  dsimp only [compressedL, embedLower, slTwistCochain, basisCubeIdx, workToCubeIdx, a']

theorem sl_compressedR_lower_eq {n : Nat} (b : Fin n) (i j : WorkIdx n) :
    let b' : Fin (n + 1) := ⟨b.val, Nat.lt_succ_of_lt b.isLt⟩
    compressedR (slTwistCochain (n + 1)) b' (embedLower i) (embedLower j) =
      compressedR (slTwistCochain n) b i j := by
  intro b'
  dsimp only [compressedR, embedLower, slTwistCochain, basisCubeIdx, workToCubeIdx, b']

theorem sl_compressedL_upper_eq {n : Nat} (hn : 4 ≤ n) (a : Fin n) (i j : WorkIdx n) :
    let a' : Fin (n + 1) := ⟨a.val, Nat.lt_succ_of_lt a.isLt⟩
    compressedL (slTwistCochain (n + 1)) a' (embedUpper i) (embedUpper j) =
      compressedL (slTwistCochain n) a i j := by
  intro a'; dsimp only [compressedL, embedUpper, basisCubeIdx, workToCubeIdx]
  have hj : j.val + 1 < 2 ^ n := by have h := j.isLt; dsimp only [workDim] at h; omega
  have hea : 1 <<< a.val < 2 ^ n := (basisCubeIdx a).isLt
  have hadd : j.val + 2 ^ n + 1 = (j.val + 1) + 2 ^ n := by omega
  have hxor : (1 <<< a.val) ^^^ (j.val + 2 ^ n + 1) = ((1 <<< a.val) ^^^ (j.val + 1)) + 2 ^ n := by
    rw [hadd]; exact xor_add_two_pow_of_lt a.isLt hj
  by_cases hcond : ((1 <<< a.val) ^^^ (j.val + 1)) = i.val + 1
  · have hcond' : ((1 <<< a'.val) ^^^ (j.val + 2 ^ n + 1)) = i.val + 2 ^ n + 1 := by
      dsimp only [a']; rw [hxor, hcond]; omega
    rw [ite_eq_left hcond', ite_eq_left hcond]
    have hidx : (⟨j.val + 2 ^ n + 1, by have h := j.isLt; dsimp only [workDim] at h; have := Nat.two_pow_pos n; rw [Nat.pow_succ]; omega⟩ : CubeIdx (n + 1)) =
      ⟨(j.val + 1) + 2 ^ n, by have := Nat.two_pow_pos n; rw [Nat.pow_succ]; omega⟩ := Fin.ext hadd
    exact (congrArg (slTwistCochain (n + 1) ⟨1 <<< a'.val, (basisCubeIdx a').isLt⟩) hidx).trans
      (slTwistCochain_upper_right hn (1 <<< a.val) (j.val + 1) hea hj)
  · have hcond' : ((1 <<< a'.val) ^^^ (j.val + 2 ^ n + 1)) ≠ i.val + 2 ^ n + 1 := by
      dsimp only [a']; rw [hxor]; omega
    rw [ite_eq_right hcond', ite_eq_right hcond]

theorem sl_compressedR_upper_eq {n : Nat} (_hn : 4 ≤ n) (b : Fin n) (i j : WorkIdx n) :
    let b' : Fin (n + 1) := ⟨b.val, Nat.lt_succ_of_lt b.isLt⟩
    compressedR (slTwistCochain (n + 1)) b' (embedUpper i) (embedUpper j) =
      compressedR (slTwistCochain n) b i j := by
  intro b'; dsimp only [compressedR, embedUpper, basisCubeIdx, workToCubeIdx]
  have hj : j.val + 1 < 2 ^ n := by have h := j.isLt; dsimp only [workDim] at h; omega
  have heb : 1 <<< b.val < 2 ^ n := (basisCubeIdx b).isLt
  have hadd : j.val + 2 ^ n + 1 = (j.val + 1) + 2 ^ n := by omega
  have hxor : (j.val + 2 ^ n + 1) ^^^ (1 <<< b.val) = ((j.val + 1) ^^^ (1 <<< b.val)) + 2 ^ n := by
    rw [Nat.xor_comm, hadd, xor_add_two_pow_of_lt b.isLt hj, Nat.xor_comm]
  by_cases hcond : ((j.val + 1) ^^^ (1 <<< b.val)) = i.val + 1
  · have hcond' : ((j.val + 2 ^ n + 1) ^^^ (1 <<< b'.val)) = i.val + 2 ^ n + 1 := by
      dsimp only [b']; rw [hxor, hcond]; omega
    rw [ite_eq_left hcond', ite_eq_left hcond]
    have hidx : (⟨j.val + 2 ^ n + 1, by have h := j.isLt; dsimp only [workDim] at h; have := Nat.two_pow_pos n; rw [Nat.pow_succ]; omega⟩ : CubeIdx (n + 1)) =
      ⟨(j.val + 1) + 2 ^ n, by have := Nat.two_pow_pos n; rw [Nat.pow_succ]; omega⟩ := Fin.ext hadd
    exact (congrArg (fun x => slTwistCochain (n + 1) x ⟨1 <<< b'.val, (basisCubeIdx b').isLt⟩) hidx).trans
      (slTwistCochain_upper_left (by have := b.isLt; omega) (j.val + 1) (1 <<< b.val) hj heb)
  · have hcond' : ((j.val + 2 ^ n + 1) ^^^ (1 <<< b'.val)) ≠ i.val + 2 ^ n + 1 := by
      dsimp only [b']; rw [hxor]; omega
    rw [ite_eq_right hcond', ite_eq_right hcond]

-- === [RANKJUMP-BLOCK 11 END] ===
-- === [RANKJUMP-BLOCK 12 START: Блочный подъём матриц liftLower и liftUpper] ===

def liftLower {n : Nat} (M : Mat (workDim n)) : Mat (workDim (n + 1)) :=
  fun p q =>
    if hp : p.val < workDim n then
      if hq : q.val < workDim n then M ⟨p.val, hp⟩ ⟨q.val, hq⟩ else 0
    else 0

def liftUpper {n : Nat} (M : Mat (workDim n)) : Mat (workDim (n + 1)) :=
  fun p q =>
    if hp : 2 ^ n ≤ p.val then
      if hq : 2 ^ n ≤ q.val then
        M ⟨p.val - 2 ^ n, by
            have h := p.isLt; dsimp only [workDim] at h ⊢
            have hdim : 2 ^ (n + 1) = 2 ^ n + 2 ^ n := by rw [Nat.pow_succ, Nat.mul_two]
            omega⟩
          ⟨q.val - 2 ^ n, by
            have h := q.isLt; dsimp only [workDim] at h ⊢
            have hdim : 2 ^ (n + 1) = 2 ^ n + 2 ^ n := by rw [Nat.pow_succ, Nat.mul_two]
            omega⟩
      else 0
    else 0

theorem liftLower_elemSkew {n : Nat} (u v : WorkIdx n) :
    liftLower (elemSkew u v) = elemSkew (embedLower u) (embedLower v) := by
  funext p q; dsimp only [liftLower, elemSkew, matSub, elemE]
  by_cases hp : p.val < workDim n
  · by_cases hq : q.val < workDim n
    · rw [dite_eq_left hp, dite_eq_left hq]; dsimp only [embedLower]; simp only [Fin.ext_iff]
    · rw [dite_eq_left hp, dite_eq_right hq]
      rw [ite_eq_right (fun h : p = embedLower u ∧ q = embedLower v => hq (by have hv := congrArg Fin.val h.2; dsimp only [embedLower] at hv; rw [hv]; exact v.isLt)),
          ite_eq_right (fun h : p = embedLower v ∧ q = embedLower u => hq (by have hv := congrArg Fin.val h.2; dsimp only [embedLower] at hv; rw [hv]; exact u.isLt)), Int.sub_self]
  · rw [dite_eq_right hp]
    rw [ite_eq_right (fun h : p = embedLower u ∧ q = embedLower v => hp (by have hv := congrArg Fin.val h.1; dsimp only [embedLower] at hv; rw [hv]; exact u.isLt)),
        ite_eq_right (fun h : p = embedLower v ∧ q = embedLower u => hp (by have hv := congrArg Fin.val h.1; dsimp only [embedLower] at hv; rw [hv]; exact v.isLt)), Int.sub_self]

theorem liftUpper_elemSkew {n : Nat} (u v : WorkIdx n) :
    liftUpper (elemSkew u v) = elemSkew (embedUpper u) (embedUpper v) := by
  funext p q; dsimp only [liftUpper, elemSkew, matSub, elemE]
  by_cases hp : 2 ^ n ≤ p.val
  · by_cases hq : 2 ^ n ≤ q.val
    · rw [dite_eq_left hp, dite_eq_left hq]; dsimp only [embedUpper]
      have h1 : (p.val - 2 ^ n = u.val ∧ q.val - 2 ^ n = v.val) ↔ (p.val = u.val + 2 ^ n ∧ q.val = v.val + 2 ^ n) := by omega
      have h2 : (p.val - 2 ^ n = v.val ∧ q.val - 2 ^ n = u.val) ↔ (p.val = v.val + 2 ^ n ∧ q.val = u.val + 2 ^ n) := by omega
      simp only [Fin.ext_iff, h1, h2]
    · rw [dite_eq_left hp, dite_eq_right hq]
      rw [ite_eq_right (fun h : p = embedUpper u ∧ q = embedUpper v => hq (by have hv := congrArg Fin.val h.2; dsimp only [embedUpper] at hv; omega)),
          ite_eq_right (fun h : p = embedUpper v ∧ q = embedUpper u => hq (by have hv := congrArg Fin.val h.2; dsimp only [embedUpper] at hv; omega)), Int.sub_self]
  · rw [dite_eq_right hp]
    rw [ite_eq_right (fun h : p = embedUpper u ∧ q = embedUpper v => hp (by have hv := congrArg Fin.val h.1; dsimp only [embedUpper] at hv; omega)),
        ite_eq_right (fun h : p = embedUpper v ∧ q = embedUpper u => hp (by have hv := congrArg Fin.val h.1; dsimp only [embedUpper] at hv; omega)), Int.sub_self]

-- === [RANKJUMP-BLOCK 12 END] ===
-- === [RANKJUMP-BLOCK 13 START: Линейность liftLower/liftUpper и подъём elemDiag/elemSym] ===

theorem liftLower_add {n : Nat} (A B : Mat (workDim n)) :
    liftLower (matAdd A B) = matAdd (liftLower A) (liftLower B) := by
  funext p q; dsimp only [liftLower, matAdd]
  by_cases hp : p.val < workDim n
  · by_cases hq : q.val < workDim n
    · rw [dite_eq_left hp, dite_eq_left hp, dite_eq_left hp, dite_eq_left hq, dite_eq_left hq, dite_eq_left hq]
    · rw [dite_eq_left hp, dite_eq_left hp, dite_eq_left hp, dite_eq_right hq, dite_eq_right hq, dite_eq_right hq, Int.add_zero]
  · rw [dite_eq_right hp, dite_eq_right hp, dite_eq_right hp, Int.add_zero]

theorem liftLower_smul {n : Nat} (c : Int) (A : Mat (workDim n)) :
    liftLower (matSmul c A) = matSmul c (liftLower A) := by
  funext p q; dsimp only [liftLower, matSmul]
  by_cases hp : p.val < workDim n
  · by_cases hq : q.val < workDim n
    · rw [dite_eq_left hp, dite_eq_left hp, dite_eq_left hq, dite_eq_left hq]
    · rw [dite_eq_left hp, dite_eq_left hp, dite_eq_right hq, dite_eq_right hq, Int.mul_zero]
  · rw [dite_eq_right hp, dite_eq_right hp, Int.mul_zero]

theorem liftLower_sub {n : Nat} (A B : Mat (workDim n)) :
    liftLower (matSub A B) = matSub (liftLower A) (liftLower B) := by
  have h1 : matSub A B = matAdd A (matSmul (-1) B) := by funext i j; dsimp only [matSub, matAdd, matSmul]; omega
  have h2 : matSub (liftLower A) (liftLower B) = matAdd (liftLower A) (matSmul (-1) (liftLower B)) := by
    funext i j; dsimp only [matSub, matAdd, matSmul]; omega
  rw [h1, h2, liftLower_add, liftLower_smul]

theorem liftUpper_add {n : Nat} (A B : Mat (workDim n)) :
    liftUpper (matAdd A B) = matAdd (liftUpper A) (liftUpper B) := by
  funext p q; dsimp only [liftUpper, matAdd]
  by_cases hp : 2 ^ n ≤ p.val
  · by_cases hq : 2 ^ n ≤ q.val
    · rw [dite_eq_left hp, dite_eq_left hp, dite_eq_left hp, dite_eq_left hq, dite_eq_left hq, dite_eq_left hq]
    · rw [dite_eq_left hp, dite_eq_left hp, dite_eq_left hp, dite_eq_right hq, dite_eq_right hq, dite_eq_right hq, Int.add_zero]
  · rw [dite_eq_right hp, dite_eq_right hp, dite_eq_right hp, Int.add_zero]

theorem liftUpper_smul {n : Nat} (c : Int) (A : Mat (workDim n)) :
    liftUpper (matSmul c A) = matSmul c (liftUpper A) := by
  funext p q; dsimp only [liftUpper, matSmul]
  by_cases hp : 2 ^ n ≤ p.val
  · by_cases hq : 2 ^ n ≤ q.val
    · rw [dite_eq_left hp, dite_eq_left hp, dite_eq_left hq, dite_eq_left hq]
    · rw [dite_eq_left hp, dite_eq_left hp, dite_eq_right hq, dite_eq_right hq, Int.mul_zero]
  · rw [dite_eq_right hp, dite_eq_right hp, Int.mul_zero]

theorem liftUpper_sub {n : Nat} (A B : Mat (workDim n)) :
    liftUpper (matSub A B) = matSub (liftUpper A) (liftUpper B) := by
  have h1 : matSub A B = matAdd A (matSmul (-1) B) := by funext i j; dsimp only [matSub, matAdd, matSmul]; omega
  have h2 : matSub (liftUpper A) (liftUpper B) = matAdd (liftUpper A) (matSmul (-1) (liftUpper B)) := by
    funext i j; dsimp only [matSub, matAdd, matSmul]; omega
  rw [h1, h2, liftUpper_add, liftUpper_smul]

theorem liftLower_elemDiag {n : Nat} (u v : WorkIdx n) :
    liftLower (elemDiag u v) = elemDiag (embedLower u) (embedLower v) := by
  funext p q; dsimp only [liftLower, elemDiag, matSub, elemE]
  by_cases hp : p.val < workDim n
  · by_cases hq : q.val < workDim n
    · rw [dite_eq_left hp, dite_eq_left hq]; dsimp only [embedLower]; simp only [Fin.ext_iff]
    · rw [dite_eq_left hp, dite_eq_right hq]
      rw [ite_eq_right (fun h : p = embedLower u ∧ q = embedLower u => hq (by have hv := congrArg Fin.val h.2; dsimp only [embedLower] at hv; rw [hv]; exact u.isLt)),
          ite_eq_right (fun h : p = embedLower v ∧ q = embedLower v => hq (by have hv := congrArg Fin.val h.2; dsimp only [embedLower] at hv; rw [hv]; exact v.isLt)), Int.sub_self]
  · rw [dite_eq_right hp]
    rw [ite_eq_right (fun h : p = embedLower u ∧ q = embedLower u => hp (by have hv := congrArg Fin.val h.1; dsimp only [embedLower] at hv; rw [hv]; exact u.isLt)),
        ite_eq_right (fun h : p = embedLower v ∧ q = embedLower v => hp (by have hv := congrArg Fin.val h.1; dsimp only [embedLower] at hv; rw [hv]; exact v.isLt)), Int.sub_self]

theorem liftUpper_elemDiag {n : Nat} (u v : WorkIdx n) :
    liftUpper (elemDiag u v) = elemDiag (embedUpper u) (embedUpper v) := by
  funext p q; dsimp only [liftUpper, elemDiag, matSub, elemE]
  by_cases hp : 2 ^ n ≤ p.val
  · by_cases hq : 2 ^ n ≤ q.val
    · rw [dite_eq_left hp, dite_eq_left hq]; dsimp only [embedUpper]
      have h1 : (p.val - 2 ^ n = u.val ∧ q.val - 2 ^ n = u.val) ↔ (p.val = u.val + 2 ^ n ∧ q.val = u.val + 2 ^ n) := by omega
      have h2 : (p.val - 2 ^ n = v.val ∧ q.val - 2 ^ n = v.val) ↔ (p.val = v.val + 2 ^ n ∧ q.val = v.val + 2 ^ n) := by omega
      simp only [Fin.ext_iff, h1, h2]
    · rw [dite_eq_left hp, dite_eq_right hq]
      rw [ite_eq_right (fun h : p = embedUpper u ∧ q = embedUpper u => hq (by have hv := congrArg Fin.val h.2; dsimp only [embedUpper] at hv; omega)),
          ite_eq_right (fun h : p = embedUpper v ∧ q = embedUpper v => hq (by have hv := congrArg Fin.val h.2; dsimp only [embedUpper] at hv; omega)), Int.sub_self]
  · rw [dite_eq_right hp]
    rw [ite_eq_right (fun h : p = embedUpper u ∧ q = embedUpper u => hp (by have hv := congrArg Fin.val h.1; dsimp only [embedUpper] at hv; omega)),
        ite_eq_right (fun h : p = embedUpper v ∧ q = embedUpper v => hp (by have hv := congrArg Fin.val h.1; dsimp only [embedUpper] at hv; omega)), Int.sub_self]

-- === [RANKJUMP-BLOCK 13 END] ===
-- === [RANKJUMP-BLOCK 14 START: Свёртка нижнего полукуба и гомоморфизм liftLower_comm] ===

private theorem foldl_trunc_lower (n : Nat) (hn : 2 ≤ n) (g : WorkIdx (n + 1) → Int)
    (hz : ∀ k : WorkIdx (n + 1), ¬(k.val < workDim n) → g k = 0) :
    Fin.foldl (workDim (n + 1)) (fun acc k => acc + g k) 0 =
    Fin.foldl (workDim n) (fun acc k => acc + g (embedLower k)) 0 := by
  have hlt : workDim n < workDim (n + 1) := by
    have hp4 : 4 ≤ 2 ^ n := Nat.pow_le_pow_right (by decide : 1 ≤ 2) hn
    dsimp only [workDim]; rw [Nat.pow_succ, Nat.mul_two]; omega
  have gen : ∀ (lim : Nat) (hl : lim ≤ workDim (n + 1)),
      Fin.foldl lim (fun acc (k : Fin lim) => acc + g ⟨k.val, Nat.lt_of_lt_of_le k.isLt hl⟩) 0 =
      if h : lim ≤ workDim n then
        Fin.foldl lim (fun acc (k : Fin lim) => acc + g (embedLower ⟨k.val, Nat.lt_of_lt_of_le k.isLt h⟩)) 0
      else
        Fin.foldl (workDim n) (fun acc k => acc + g (embedLower k)) 0 := by
    intro lim; induction lim with
    | zero => intro _; rw [dite_eq_left (Nat.zero_le _)]; rfl
    | succ d ih =>
      intro hl; rw [Fin.foldl_succ_last]; dsimp only [Fin.val_castSucc, Fin.val_last]
      rw [ih (Nat.le_of_succ_le hl)]
      by_cases hsd : d + 1 ≤ workDim n
      · rw [dite_eq_left (Nat.le_of_succ_le hsd), dite_eq_left hsd, Fin.foldl_succ_last]
        dsimp only [Fin.val_castSucc, Fin.val_last]; rfl
      · rw [dite_eq_right hsd, hz ⟨d, hl⟩ (by dsimp only; omega), Int.add_zero]
        by_cases hd : d ≤ workDim n
        · rw [dite_eq_left hd]
          have hfin : ∀ (m : Nat) (hm : m = workDim n),
              Fin.foldl m (fun acc (k : Fin m) => acc + g (embedLower ⟨k.val, hm ▸ k.isLt⟩)) 0 =
              Fin.foldl (workDim n) (fun acc k => acc + g (embedLower k)) 0 := by
            intro m hm; subst hm; rfl
          exact hfin d (by omega)
        · rw [dite_eq_right hd]
  have h0 := gen (workDim (n + 1)) (Nat.le_refl _)
  rw [dite_eq_right (by omega : ¬(workDim (n + 1) ≤ workDim n))] at h0; exact h0

theorem liftLower_mul {n : Nat} (hn : 2 ≤ n) (A B : Mat (workDim n)) :
    liftLower (matMul A B) = matMul (liftLower A) (liftLower B) := by
  funext p q; dsimp only [liftLower, matMul]
  by_cases hp : p.val < workDim n
  · by_cases hq : q.val < workDim n
    · rw [dite_eq_left hp, dite_eq_left hq]
      rw [foldl_trunc_lower n hn _ (fun k hk => by rw [dite_eq_right hk, Int.mul_zero])]
      refine congrArg (fun fn => Fin.foldl (workDim n) fn 0) ?_
      funext acc k
      have hk : (embedLower k).val < workDim n := k.isLt
      rw [dite_eq_left hp, dite_eq_left hk, dite_eq_left hk, dite_eq_left hq]; rfl
    · rw [dite_eq_left hp, dite_eq_right hq]; symm
      apply foldl_zero_int; intro k
      by_cases hk : k.val < workDim n
      · rw [dite_eq_left hk, dite_eq_right hq, Int.mul_zero]
      · rw [dite_eq_right hk, Int.mul_zero]
  · rw [dite_eq_right hp]; symm
    apply foldl_zero_int; intro _; rw [dite_eq_right hp, Int.zero_mul]

theorem liftLower_comm {n : Nat} (hn : 2 ≤ n) (A B : Mat (workDim n)) :
    liftLower (matComm A B) = matComm (liftLower A) (liftLower B) := by
  dsimp only [matComm]; rw [liftLower_sub, liftLower_mul hn A B, liftLower_mul hn B A]

-- === [RANKJUMP-BLOCK 14 END] ===
-- === [RANKJUMP-BLOCK 15 START: Свёртка верхнего полукуба через сдвиг] ===

theorem sub_two_pow_lt_workDim {n : Nat} (p : WorkIdx (n + 1)) (hp : 2 ^ n ≤ p.val) :
    p.val - 2 ^ n < workDim n := by
  have : p.val < 2 ^ (n + 1) - 2 := p.isLt
  have : 2 ^ (n + 1) = 2 ^ n + 2 ^ n := by rw [Nat.pow_succ, Nat.mul_two]
  dsimp only [workDim]
  omega

private def natSumU : Nat → (Nat → Int) → Int
  | 0, _ => 0
  | d + 1, f => natSumU d f + f d

private theorem foldl_eq_natSumU (m : Nat) (f : Nat → Int) :
    Fin.foldl m (fun acc (k : Fin m) => acc + f k.val) 0 = natSumU m f := by
  induction m with
  | zero => rfl
  | succ d ih =>
    rw [Fin.foldl_succ_last]; dsimp only [Fin.val_castSucc, Fin.val_last, natSumU]; rw [ih]

private theorem natSumU_zero (a : Nat) (f : Nat → Int) (hz : ∀ k : Nat, k < a → f k = 0) :
    natSumU a f = 0 := by
  induction a with
  | zero => rfl
  | succ d ih =>
    dsimp only [natSumU]
    rw [ih (fun k hk => hz k (Nat.lt_succ_of_lt hk)), hz d (Nat.lt_succ_self d), Int.add_zero]

private theorem natSumU_split (a b : Nat) (f : Nat → Int) (hz : ∀ k : Nat, k < a → f k = 0) :
    natSumU (a + b) f = natSumU b (fun d => f (a + d)) := by
  induction b with
  | zero => exact natSumU_zero a f hz
  | succ d ih => rw [Nat.add_succ]; dsimp only [natSumU]; rw [ih]

theorem foldl_shift_upper (n : Nat) (hn : 2 ≤ n) (g : WorkIdx (n + 1) → Int)
    (hz : ∀ k : WorkIdx (n + 1), ¬(2 ^ n ≤ k.val) → g k = 0) :
    Fin.foldl (workDim (n + 1)) (fun acc k => acc + g k) 0 =
    Fin.foldl (workDim n) (fun acc k => acc + g (embedUpper k)) 0 := by
  have hdim : workDim (n + 1) = 2 ^ n + workDim n := by
    have : 4 ≤ 2 ^ n := Nat.pow_le_pow_right (by decide : 1 ≤ 2) hn
    dsimp only [workDim]; rw [Nat.pow_succ, Nat.mul_two]; omega
  let f : Nat → Int := fun k => if hk : k < workDim (n + 1) then g ⟨k, hk⟩ else 0
  have hL : (fun acc (k : WorkIdx (n + 1)) => acc + g k) =
      (fun acc (k : WorkIdx (n + 1)) => acc + f k.val) := by
    funext acc k; dsimp only [f]; rw [dite_eq_left k.isLt]
  have hR : (fun acc (k : WorkIdx n) => acc + g (embedUpper k)) =
      (fun acc (k : WorkIdx n) => acc + f (2 ^ n + k.val)) := by
    funext acc k
    have : (embedUpper k).val < workDim (n + 1) := (embedUpper k).isLt
    have hlt : 2 ^ n + k.val < workDim (n + 1) := by dsimp only [embedUpper] at this; omega
    have heq : (⟨2 ^ n + k.val, hlt⟩ : WorkIdx (n + 1)) = embedUpper k := by
      apply Fin.ext; dsimp only [embedUpper]; omega
    dsimp only [f]
    have hd : (if hk : 2 ^ n + k.val < workDim (n + 1) then g ⟨2 ^ n + k.val, hk⟩ else 0) =
        g ⟨2 ^ n + k.val, hlt⟩ :=
      dite_eq_left (c := 2 ^ n + k.val < workDim (n + 1))
        (t := fun hk => g ⟨2 ^ n + k.val, hk⟩) (e := fun _ => (0 : Int)) hlt
    exact (congrArg (fun x => acc + g x) heq.symm).trans (congrArg (acc + ·) hd.symm)
  rw [hL, hR, foldl_eq_natSumU (workDim (n + 1)) f,
      foldl_eq_natSumU (workDim n) (fun d => f (2 ^ n + d)), hdim]
  exact natSumU_split (2 ^ n) (workDim n) f (fun k hk => by
    have hlt : k < workDim (n + 1) := by omega
    dsimp only [f]; rw [dite_eq_left hlt]; exact hz ⟨k, hlt⟩ (by dsimp only; omega))

-- === [RANKJUMP-BLOCK 15 END] ===
-- === [RANKJUMP-BLOCK 16 START: Гомоморфизм верхнего полукуба liftUpper_mul и liftUpper_comm] ===

private theorem liftUpper_apply_pos {n : Nat} (M : Mat (workDim n)) (p q : WorkIdx (n + 1))
    (hp : 2 ^ n ≤ p.val) (hq : 2 ^ n ≤ q.val) :
    liftUpper M p q = M ⟨p.val - 2 ^ n, sub_two_pow_lt_workDim p hp⟩ ⟨q.val - 2 ^ n, sub_two_pow_lt_workDim q hq⟩ := by
  dsimp only [liftUpper]; rw [dite_eq_left hp, dite_eq_left hq]

theorem liftUpper_mul {n : Nat} (hn : 2 ≤ n) (A B : Mat (workDim n)) :
    liftUpper (matMul A B) = matMul (liftUpper A) (liftUpper B) := by
  funext p q
  by_cases hp : 2 ^ n ≤ p.val
  · by_cases hq : 2 ^ n ≤ q.val
    · rw [liftUpper_apply_pos (matMul A B) p q hp hq]
      dsimp only [matMul]
      rw [foldl_shift_upper n hn _ (fun k hk => by
            dsimp only [liftUpper]; rw [dite_eq_right hk, Int.mul_zero])]
      refine congrArg (fun fn => Fin.foldl (workDim n) fn 0) ?_
      funext acc k
      have hk : 2 ^ n ≤ (embedUpper k).val := by dsimp only [embedUpper]; omega
      have hfin : (⟨(embedUpper k).val - 2 ^ n, sub_two_pow_lt_workDim (embedUpper k) hk⟩ : WorkIdx n) = k :=
        Fin.ext (by dsimp only [embedUpper]; omega)
      have hA : liftUpper A p (embedUpper k) = A ⟨p.val - 2 ^ n, sub_two_pow_lt_workDim p hp⟩ k :=
        (liftUpper_apply_pos A p (embedUpper k) hp hk).trans
          (congrArg (A ⟨p.val - 2 ^ n, sub_two_pow_lt_workDim p hp⟩) hfin)
      have hB : liftUpper B (embedUpper k) q = B k ⟨q.val - 2 ^ n, sub_two_pow_lt_workDim q hq⟩ :=
        (liftUpper_apply_pos B (embedUpper k) q hk hq).trans
          (congrArg (fun x => B x ⟨q.val - 2 ^ n, sub_two_pow_lt_workDim q hq⟩) hfin)
      rw [hA, hB]
    · have hLHS : liftUpper (matMul A B) p q = 0 := by
        dsimp only [liftUpper]; rw [dite_eq_left hp, dite_eq_right hq]
      rw [hLHS]; symm; dsimp only [matMul]
      apply foldl_zero_int; intro k; dsimp only [liftUpper]
      by_cases hk : 2 ^ n ≤ k.val
      · rw [dite_eq_left hk, dite_eq_right hq, Int.mul_zero]
      · rw [dite_eq_right hk, Int.mul_zero]
  · have hLHS : liftUpper (matMul A B) p q = 0 := by
      dsimp only [liftUpper]; rw [dite_eq_right hp]
    rw [hLHS]; symm; dsimp only [matMul]
    apply foldl_zero_int; intro _; dsimp only [liftUpper]; rw [dite_eq_right hp, Int.zero_mul]

theorem liftUpper_comm {n : Nat} (hn : 2 ≤ n) (A B : Mat (workDim n)) :
    liftUpper (matComm A B) = matComm (liftUpper A) (liftUpper B) := by
  dsimp only [matComm]; rw [liftUpper_sub, liftUpper_mul hn A B, liftUpper_mul hn B A]

-- === [RANKJUMP-BLOCK 16 END] ===

-- === [RANKJUMP-BLOCK 17A START: Квадранты LL и UU для L_a^{(n+1)}] ===

private theorem xor_lt_two_pow_iff {a x n : Nat} (ha : a < 2 ^ n) :
    (a ^^^ x) < 2 ^ n ↔ x < 2 ^ n := by
  refine ⟨fun h => ?_, fun h => Nat.xor_lt_two_pow ha h⟩
  have h1 : a ^^^ (a ^^^ x) = x := by rw [← Nat.xor_assoc, Nat.xor_self, Nat.zero_xor]
  rw [← h1]; exact Nat.xor_lt_two_pow ha h

private theorem compressedL_sl_quad_LL (n : Nat) (a : Fin n) (p q : WorkIdx (n + 1))
    (hp : p.val < workDim n) (hq : q.val < workDim n) :
    let a' : Fin (n + 1) := ⟨a.val, Nat.lt_succ_of_lt a.isLt⟩
    compressedL (slTwistCochain (n + 1)) a' p q =
      matAdd (liftLower (compressedL (slTwistCochain n) a)) (liftUpper (compressedL (slTwistCochain n) a)) p q := by
  intro a'; dsimp only [matAdd, liftLower, liftUpper]
  have : p.val < 2 ^ n - 2 := hp
  have hup : ¬(2 ^ n ≤ p.val) := by omega
  rw [dite_eq_left hp, dite_eq_left hq, dite_eq_right hup, Int.add_zero]
  exact sl_compressedL_lower_eq a ⟨p.val, hp⟩ ⟨q.val, hq⟩

private theorem compressedL_sl_quad_UU (n : Nat) (hn : 4 ≤ n) (a : Fin n) (p q : WorkIdx (n + 1))
    (hp : 2 ^ n ≤ p.val) (hq : 2 ^ n ≤ q.val) :
    let a' : Fin (n + 1) := ⟨a.val, Nat.lt_succ_of_lt a.isLt⟩
    compressedL (slTwistCochain (n + 1)) a' p q =
      matAdd (liftLower (compressedL (slTwistCochain n) a)) (liftUpper (compressedL (slTwistCochain n) a)) p q := by
  intro a'; dsimp only [matAdd, liftLower, liftUpper]
  have : ¬(p.val < 2 ^ n - 2) := by omega
  have hlow : ¬(p.val < workDim n) := this
  rw [dite_eq_right hlow, dite_eq_left hp, dite_eq_left hq, Int.zero_add]
  let p0 : WorkIdx n := ⟨p.val - 2 ^ n, sub_two_pow_lt_workDim p hp⟩
  let q0 : WorkIdx n := ⟨q.val - 2 ^ n, sub_two_pow_lt_workDim q hq⟩
  have hp_eq : p = embedUpper p0 := Fin.ext (by dsimp only [embedUpper, p0]; omega)
  have hq_eq : q = embedUpper q0 := Fin.ext (by dsimp only [embedUpper, q0]; omega)
  exact (congrArg (fun x => compressedL (slTwistCochain (n + 1)) a' x q) hp_eq).trans
    ((congrArg (compressedL (slTwistCochain (n + 1)) a' (embedUpper p0)) hq_eq).trans
      (sl_compressedL_upper_eq hn a p0 q0))

-- === [RANKJUMP-BLOCK 17A END] ===
-- === [RANKJUMP-BLOCK 17B START: Внедиагональные квадранты L_a^{(n+1)}] ===

private theorem compressedL_sl_quad_off (n : Nat) (hn : 4 ≤ n) (a : Fin n) (p q : WorkIdx (n + 1))
    (h1 : p.val < 2 ^ n - 2 → ¬(q.val < 2 ^ n - 2)) (h2 : 2 ^ n ≤ p.val → ¬(2 ^ n ≤ q.val))
    (hp_ne1 : p.val ≠ 2 ^ n - 2) (hp_ne2 : p.val ≠ 2 ^ n - 1)
    (hq_ne1 : q.val ≠ 2 ^ n - 2) (hq_ne2 : q.val ≠ 2 ^ n - 1) :
    let a' : Fin (n + 1) := ⟨a.val, Nat.lt_succ_of_lt a.isLt⟩
    compressedL (slTwistCochain (n + 1)) a' p q =
      matAdd (liftLower (compressedL (slTwistCochain n) a)) (liftUpper (compressedL (slTwistCochain n) a)) p q := by
  intro a'; have ha : 1 <<< a.val < 2 ^ n := (basisCubeIdx a).isLt
  have : 16 ≤ 2 ^ n := Nat.pow_le_pow_right (by decide : 1 ≤ 2) hn
  have hRHS : matAdd (liftLower (compressedL (slTwistCochain n) a)) (liftUpper (compressedL (slTwistCochain n) a)) p q = 0 := by
    dsimp only [matAdd, liftLower, liftUpper]
    by_cases hp_l : p.val < workDim n
    · have : p.val < 2 ^ n - 2 := hp_l
      have hnot_ql : ¬(q.val < workDim n) := by exact h1 this
      rw [dite_eq_left hp_l, dite_eq_right hnot_ql, dite_eq_right (by omega : ¬(2 ^ n ≤ p.val)), Int.add_zero]
    · rw [dite_eq_right hp_l]; by_cases hp_u : 2 ^ n ≤ p.val
      · rw [dite_eq_left hp_u, dite_eq_right (h2 hp_u), Int.zero_add]
      · rw [dite_eq_right hp_u, Int.zero_add]
  rw [hRHS]; dsimp only [compressedL, a']
  by_cases hp_l : p.val < 2 ^ n - 2
  · apply ite_eq_right; intro hxor
    have : ¬(q.val < 2 ^ n - 2) := h1 hp_l
    have : q.val + 1 < 2 ^ n := (xor_lt_two_pow_iff ha).mp (by rw [hxor]; omega)
    omega
  · by_cases hp_u : 2 ^ n ≤ p.val
    · apply ite_eq_right; intro hxor
      have : ¬(2 ^ n ≤ q.val) := h2 hp_u
      have : (1 <<< a.val) ^^^ (q.val + 1) < 2 ^ n := Nat.xor_lt_two_pow ha (by omega)
      rw [hxor] at this; omega
    · exfalso; omega

-- === [RANKJUMP-BLOCK 17B END] ===
-- === [RANKJUMP-BLOCK 17C START: Финальная сборка расщепления L_a^{(n+1)} вне экватора] ===

theorem compressedL_sl_split_off_eq (n : Nat) (hn : 4 ≤ n) (a : Fin n) (p q : WorkIdx (n + 1))
    (hp_ne1 : p.val ≠ 2 ^ n - 2) (hp_ne2 : p.val ≠ 2 ^ n - 1)
    (hq_ne1 : q.val ≠ 2 ^ n - 2) (hq_ne2 : q.val ≠ 2 ^ n - 1) :
    let a' : Fin (n + 1) := ⟨a.val, Nat.lt_succ_of_lt a.isLt⟩
    compressedL (slTwistCochain (n + 1)) a' p q =
      matAdd (liftLower (compressedL (slTwistCochain n) a)) (liftUpper (compressedL (slTwistCochain n) a)) p q := by
  have : 16 ≤ 2 ^ n := Nat.pow_le_pow_right (by decide : 1 ≤ 2) hn
  by_cases hp_l : p.val < workDim n
  · by_cases hq_l : q.val < workDim n
    · exact compressedL_sl_quad_LL n a p q hp_l hq_l
    · exact compressedL_sl_quad_off n hn a p q (fun _ => (hq_l : ¬(q.val < 2 ^ n - 2)))
        (fun hp_u => by have : p.val < 2 ^ n - 2 := hp_l; omega) hp_ne1 hp_ne2 hq_ne1 hq_ne2
  · by_cases hp_u : 2 ^ n ≤ p.val
    · by_cases hq_u : 2 ^ n ≤ q.val
      · exact compressedL_sl_quad_UU n hn a p q hp_u hq_u
      · exact compressedL_sl_quad_off n hn a p q (fun h => by exfalso; exact hp_l (h : p.val < workDim n))
          (fun _ => hq_u) hp_ne1 hp_ne2 hq_ne1 hq_ne2
    · exfalso; have : ¬(p.val < 2 ^ n - 2) := hp_l; omega

-- === [RANKJUMP-BLOCK 17C END] ===
-- === [RANKJUMP-BLOCK 18A START: Квадранты LL и UU для R_b^{(n+1)}] ===

private theorem compressedR_sl_quad_LL (n : Nat) (b : Fin n) (p q : WorkIdx (n + 1))
    (hp : p.val < workDim n) (hq : q.val < workDim n) :
    let b' : Fin (n + 1) := ⟨b.val, Nat.lt_succ_of_lt b.isLt⟩
    compressedR (slTwistCochain (n + 1)) b' p q =
      matAdd (liftLower (compressedR (slTwistCochain n) b)) (liftUpper (compressedR (slTwistCochain n) b)) p q := by
  intro b'; dsimp only [matAdd, liftLower, liftUpper]
  have : p.val < 2 ^ n - 2 := hp
  have hup : ¬(2 ^ n ≤ p.val) := by omega
  rw [dite_eq_left hp, dite_eq_left hq, dite_eq_right hup, Int.add_zero]
  exact sl_compressedR_lower_eq b ⟨p.val, hp⟩ ⟨q.val, hq⟩

private theorem compressedR_sl_quad_UU (n : Nat) (hn : 4 ≤ n) (b : Fin n) (p q : WorkIdx (n + 1))
    (hp : 2 ^ n ≤ p.val) (hq : 2 ^ n ≤ q.val) :
    let b' : Fin (n + 1) := ⟨b.val, Nat.lt_succ_of_lt b.isLt⟩
    compressedR (slTwistCochain (n + 1)) b' p q =
      matAdd (liftLower (compressedR (slTwistCochain n) b)) (liftUpper (compressedR (slTwistCochain n) b)) p q := by
  intro b'; dsimp only [matAdd, liftLower, liftUpper]
  have : ¬(p.val < 2 ^ n - 2) := by omega
  have hlow : ¬(p.val < workDim n) := this
  rw [dite_eq_right hlow, dite_eq_left hp, dite_eq_left hq, Int.zero_add]
  let p0 : WorkIdx n := ⟨p.val - 2 ^ n, sub_two_pow_lt_workDim p hp⟩
  let q0 : WorkIdx n := ⟨q.val - 2 ^ n, sub_two_pow_lt_workDim q hq⟩
  have hp_eq : p = embedUpper p0 := Fin.ext (by dsimp only [embedUpper, p0]; omega)
  have hq_eq : q = embedUpper q0 := Fin.ext (by dsimp only [embedUpper, q0]; omega)
  exact (congrArg (fun x => compressedR (slTwistCochain (n + 1)) b' x q) hp_eq).trans
    ((congrArg (compressedR (slTwistCochain (n + 1)) b' (embedUpper p0)) hq_eq).trans
      (sl_compressedR_upper_eq hn b p0 q0))

-- === [RANKJUMP-BLOCK 18A END] ===
-- === [RANKJUMP-BLOCK 18B START: Внедиагональные квадранты R_b^{(n+1)}] ===

private theorem compressedR_sl_quad_off (n : Nat) (hn : 4 ≤ n) (b : Fin n) (p q : WorkIdx (n + 1))
    (h1 : p.val < 2 ^ n - 2 → ¬(q.val < 2 ^ n - 2)) (h2 : 2 ^ n ≤ p.val → ¬(2 ^ n ≤ q.val))
    (hp_ne1 : p.val ≠ 2 ^ n - 2) (hp_ne2 : p.val ≠ 2 ^ n - 1)
    (hq_ne1 : q.val ≠ 2 ^ n - 2) (hq_ne2 : q.val ≠ 2 ^ n - 1) :
    let b' : Fin (n + 1) := ⟨b.val, Nat.lt_succ_of_lt b.isLt⟩
    compressedR (slTwistCochain (n + 1)) b' p q =
      matAdd (liftLower (compressedR (slTwistCochain n) b)) (liftUpper (compressedR (slTwistCochain n) b)) p q := by
  intro b'; have hb : 1 <<< b.val < 2 ^ n := (basisCubeIdx b).isLt
  have : 16 ≤ 2 ^ n := Nat.pow_le_pow_right (by decide : 1 ≤ 2) hn
  have hRHS : matAdd (liftLower (compressedR (slTwistCochain n) b)) (liftUpper (compressedR (slTwistCochain n) b)) p q = 0 := by
    dsimp only [matAdd, liftLower, liftUpper]
    by_cases hp_l : p.val < workDim n
    · have : p.val < 2 ^ n - 2 := hp_l
      have hnot_ql : ¬(q.val < workDim n) := by exact h1 this
      rw [dite_eq_left hp_l, dite_eq_right hnot_ql, dite_eq_right (by omega : ¬(2 ^ n ≤ p.val)), Int.add_zero]
    · rw [dite_eq_right hp_l]; by_cases hp_u : 2 ^ n ≤ p.val
      · rw [dite_eq_left hp_u, dite_eq_right (h2 hp_u), Int.zero_add]
      · rw [dite_eq_right hp_u, Int.zero_add]
  rw [hRHS]; dsimp only [compressedR, b']
  by_cases hp_l : p.val < 2 ^ n - 2
  · apply ite_eq_right; intro hxor; rw [Nat.xor_comm] at hxor
    have : ¬(q.val < 2 ^ n - 2) := h1 hp_l
    have : q.val + 1 < 2 ^ n := (xor_lt_two_pow_iff hb).mp (by rw [hxor]; omega); omega
  · by_cases hp_u : 2 ^ n ≤ p.val
    · apply ite_eq_right; intro hxor; rw [Nat.xor_comm] at hxor
      have : ¬(2 ^ n ≤ q.val) := h2 hp_u
      have : (1 <<< b.val) ^^^ (q.val + 1) < 2 ^ n := Nat.xor_lt_two_pow hb (by omega)
      rw [hxor] at this; omega
    · exfalso; omega

-- === [RANKJUMP-BLOCK 18B END] ===

-- === [RANKJUMP-BLOCK 18C START: Финальная сборка расщепления R_b^{(n+1)} вне экватора] ===

theorem compressedR_sl_split_off_eq (n : Nat) (hn : 4 ≤ n) (b : Fin n) (p q : WorkIdx (n + 1))
    (hp_ne1 : p.val ≠ 2 ^ n - 2) (hp_ne2 : p.val ≠ 2 ^ n - 1)
    (hq_ne1 : q.val ≠ 2 ^ n - 2) (hq_ne2 : q.val ≠ 2 ^ n - 1) :
    let b' : Fin (n + 1) := ⟨b.val, Nat.lt_succ_of_lt b.isLt⟩
    compressedR (slTwistCochain (n + 1)) b' p q =
      matAdd (liftLower (compressedR (slTwistCochain n) b)) (liftUpper (compressedR (slTwistCochain n) b)) p q := by
  have : 16 ≤ 2 ^ n := Nat.pow_le_pow_right (by decide : 1 ≤ 2) hn
  by_cases hp_l : p.val < workDim n
  · by_cases hq_l : q.val < workDim n
    · exact compressedR_sl_quad_LL n b p q hp_l hq_l
    · exact compressedR_sl_quad_off n hn b p q (fun _ => (hq_l : ¬(q.val < 2 ^ n - 2)))
        (fun hp_u => by have : p.val < 2 ^ n - 2 := hp_l; omega) hp_ne1 hp_ne2 hq_ne1 hq_ne2
  · by_cases hp_u : 2 ^ n ≤ p.val
    · by_cases hq_u : 2 ^ n ≤ q.val
      · exact compressedR_sl_quad_UU n hn b p q hp_u hq_u
      · exact compressedR_sl_quad_off n hn b p q (fun h => by exfalso; exact hp_l (h : p.val < workDim n))
          (fun _ => hq_u) hp_ne1 hp_ne2 hq_ne1 hq_ne2
    · exfalso; have : ¬(p.val < 2 ^ n - 2) := hp_l; omega

-- === [RANKJUMP-BLOCK 18C END] ===
-- === [RANKJUMP-BLOCK 19A START: Действие тора Картана [H_{u,v}, E_{u,v}] = 2 E_{u,v}] ===

theorem matComm_elemDiag_elemE {m : Nat} (u v : Fin m) (huv : u ≠ v) :
    matComm (elemDiag u v) (elemE u v) = matSmul 2 (elemE u v) := by
  dsimp only [matComm, elemDiag]
  rw [matMul_sub_left (elemE u u) (elemE v v) (elemE u v),
      matMul_sub_right (elemE u v) (elemE u u) (elemE v v),
      matMul_elemE_eq u u v, matMul_elemE_ne v v u v huv.symm,
      matMul_elemE_ne u v u u huv.symm, matMul_elemE_eq u v v]
  funext i j; dsimp only [matSub, matSmul]; omega

-- === [RANKJUMP-BLOCK 19A END] ===
-- === [RANKJUMP-BLOCK 19B START: Точная весовая формула двойного коммутатора с H_{u,v}] ===

private theorem matComm_elemDiag_apply {m : Nat} (u v : Fin m) (X : Mat m) (i j : Fin m) :
    matComm (elemDiag u v) X i j =
      ((if i = u then X u j else 0) - (if i = v then X v j else 0)) -
      ((if j = u then X i u else 0) - (if j = v then X i v else 0)) := by
  dsimp only [matComm, elemDiag, matSub]
  rw [matMul_sub_left (elemE u u) (elemE v v) X, matMul_sub_right X (elemE u u) (elemE v v)]
  dsimp only [matSub]; rw [matMul_elemE_left, matMul_elemE_left, matMul_elemE_right, matMul_elemE_right]

private theorem ite_eq_left' {α : Type} {c : Prop} [h : Decidable c] (hc : c) (t e : α) :
    @ite α c h t e = t := by
  cases h with | isFalse hn => exact absurd hc hn | isTrue _ => rfl

private theorem ite_eq_right' {α : Type} {c : Prop} [h : Decidable c] (hc : ¬c) (t e : α) :
    @ite α c h t e = e := by
  cases h with | isFalse _ => rfl | isTrue hp => exact absurd hp hc

def diagWeight {m : Nat} (u v i j : Fin m) : Int :=
  ((if i = u then 1 else 0) - (if i = v then 1 else 0)) -
  ((if j = u then 1 else 0) - (if j = v then 1 else 0))

theorem matComm_elemDiag_eq_diagWeight {m : Nat} (u v : Fin m) (X : Mat m) (i j : Fin m) :
    matComm (elemDiag u v) X i j = diagWeight u v i j * X i j := by
  have h1 : (if i = u then X u j else 0) = (if i = u then (1 : Int) else 0) * X i j := by
    by_cases h : i = u
    · rw [ite_eq_left' h, ite_eq_left' h, h, Int.one_mul]
    · rw [ite_eq_right' h, ite_eq_right' h, Int.zero_mul]
  have h2 : (if i = v then X v j else 0) = (if i = v then (1 : Int) else 0) * X i j := by
    by_cases h : i = v
    · rw [ite_eq_left' h, ite_eq_left' h, h, Int.one_mul]
    · rw [ite_eq_right' h, ite_eq_right' h, Int.zero_mul]
  have h3 : (if j = u then X i u else 0) = (if j = u then (1 : Int) else 0) * X i j := by
    by_cases h : j = u
    · rw [ite_eq_left' h, ite_eq_left' h, h, Int.one_mul]
    · rw [ite_eq_right' h, ite_eq_right' h, Int.zero_mul]
  have h4 : (if j = v then X i v else 0) = (if j = v then (1 : Int) else 0) * X i j := by
    by_cases h : j = v
    · rw [ite_eq_left' h, ite_eq_left' h, h, Int.one_mul]
    · rw [ite_eq_right' h, ite_eq_right' h, Int.zero_mul]
  rw [matComm_elemDiag_apply, h1, h2, h3, h4]
  dsimp only [diagWeight]; rw [Int.sub_mul, Int.sub_mul, Int.sub_mul]

theorem double_comm_elemDiag_apply {m : Nat} (M : Mat m) (u v i j : Fin m) :
    matComm (elemDiag u v) (matComm (elemDiag u v) M) i j =
      diagWeight u v i j * (diagWeight u v i j * M i j) := by
  rw [matComm_elemDiag_eq_diagWeight, matComm_elemDiag_eq_diagWeight]

-- === [RANKJUMP-BLOCK 19B END] ===
-- === [RANKJUMP-BLOCK 20A START: Кубический фильтр [H, [H, [H, M]]] - [H, M]] ===

private theorem diagWeight_cubic_cases {m : Nat} (u v i j : Fin m) (huv : u ≠ v) :
    (diagWeight u v i j * diagWeight u v i j - 1) * diagWeight u v i j =
      (if i = u ∧ j = v then 6 else 0) + (if i = v ∧ j = u then -6 else 0) := by
  dsimp only [diagWeight]
  by_cases hiu : i = u
  · have hiv : i ≠ v := fun h => huv (hiu.symm.trans h)
    rw [ite_eq_left' hiu, ite_eq_right' hiv, ite_eq_right' (fun h : i = v ∧ j = u => hiv h.1)]
    by_cases hju : j = u
    · have hjv : j ≠ v := fun h => huv (hju.symm.trans h)
      rw [ite_eq_left' hju, ite_eq_right' hjv, ite_eq_right' (fun h : i = u ∧ j = v => hjv h.2)]; decide
    · by_cases hjv : j = v
      · rw [ite_eq_right' hju, ite_eq_left' hjv, ite_eq_left' ⟨hiu, hjv⟩]; decide
      · rw [ite_eq_right' hju, ite_eq_right' hjv, ite_eq_right' (fun h : i = u ∧ j = v => hjv h.2)]; decide
  · by_cases hiv : i = v
    · rw [ite_eq_right' hiu, ite_eq_left' hiv, ite_eq_right' (fun h : i = u ∧ j = v => hiu h.1)]
      by_cases hju : j = u
      · have hjv : j ≠ v := fun h => huv (hju.symm.trans h)
        rw [ite_eq_left' hju, ite_eq_right' hjv, ite_eq_left' ⟨hiv, hju⟩]; decide
      · by_cases hjv : j = v
        · rw [ite_eq_right' hju, ite_eq_left' hjv, ite_eq_right' (fun h : i = v ∧ j = u => hju h.2)]; decide
        · rw [ite_eq_right' hju, ite_eq_right' hjv, ite_eq_right' (fun h : i = v ∧ j = u => hju h.2)]; decide
    · rw [ite_eq_right' hiu, ite_eq_right' hiv,
          ite_eq_right' (fun h : i = u ∧ j = v => hiu h.1), ite_eq_right' (fun h : i = v ∧ j = u => hiv h.1)]
      by_cases hju : j = u
      · have hjv : j ≠ v := fun h => huv (hju.symm.trans h)
        rw [ite_eq_left' hju, ite_eq_right' hjv]; decide
      · by_cases hjv : j = v
        · rw [ite_eq_right' hju, ite_eq_left' hjv]; decide
        · rw [ite_eq_right' hju, ite_eq_right' hjv]; decide

theorem cubic_filter_elemDiag {m : Nat} (M : Mat m) (u v : Fin m) (huv : u ≠ v) :
    matSub (matComm (elemDiag u v) (matComm (elemDiag u v) (matComm (elemDiag u v) M)))
           (matComm (elemDiag u v) M) =
      matAdd (matSmul (6 * M u v) (elemE u v)) (matSmul (-6 * M v u) (elemE v u)) := by
  funext i j; dsimp only [matSub, matAdd, matSmul, elemE]
  rw [double_comm_elemDiag_apply, matComm_elemDiag_eq_diagWeight, ← Int.mul_assoc]
  have hw : (diagWeight u v i j * diagWeight u v i j) * (diagWeight u v i j * M i j) -
      diagWeight u v i j * M i j =
      ((diagWeight u v i j * diagWeight u v i j - 1) * diagWeight u v i j) * M i j := by
    rw [Int.sub_mul, Int.sub_mul, Int.one_mul, ← Int.mul_assoc]
  rw [hw, diagWeight_cubic_cases u v i j huv, Int.add_mul]
  by_cases h1 : i = u ∧ j = v
  · have h2 : ¬(i = v ∧ j = u) := fun h => huv (h1.1.symm.trans h.1)
    rw [ite_eq_left' h1, ite_eq_left' h1, ite_eq_right' h2, ite_eq_right' h2, h1.1, h1.2, Int.mul_one, Int.mul_zero]; omega
  · by_cases h2 : i = v ∧ j = u
    · rw [ite_eq_right' h1, ite_eq_right' h1, ite_eq_left' h2, ite_eq_left' h2, h2.1, h2.2, Int.mul_zero, Int.mul_one]; omega
    · rw [ite_eq_right' h1, ite_eq_right' h1, ite_eq_right' h2, ite_eq_right' h2, Int.mul_zero, Int.mul_zero]; omega

-- === [RANKJUMP-BLOCK 20A END] ===
-- === [RANKJUMP-BLOCK 20B START: Извлечение 3 * M_{u,v} E_{u,v} и 3 * S_{u,v} из кубического фильтра] ===

private theorem matComm_elemDiag_cubic_out {m : Nat} (u v : Fin m) (huv : u ≠ v) (a b : Int) :
    matComm (elemDiag u v) (matAdd (matSmul a (elemE u v)) (matSmul b (elemE v u))) =
      matAdd (matSmul (2 * a) (elemE u v)) (matSmul (-2 * b) (elemE v u)) := by
  funext i j
  rw [matComm_elemDiag_eq_diagWeight]
  dsimp only [diagWeight, matAdd, matSmul, elemE]
  by_cases h1 : i = u ∧ j = v
  · have hiu : i = u := h1.1
    have hjv : j = v := h1.2
    have hiv : i ≠ v := fun h => huv (hiu.symm.trans h)
    have hju : j ≠ u := fun h => huv (h.symm.trans hjv)
    have h2 : ¬(i = v ∧ j = u) := fun h => hiv h.1
    rw [ite_eq_left' hiu, ite_eq_right' hiv, ite_eq_right' hju, ite_eq_left' hjv,
        ite_eq_left' h1, ite_eq_right' h2]
    omega
  · by_cases h2 : i = v ∧ j = u
    · have hiv : i = v := h2.1
      have hju : j = u := h2.2
      have hiu : i ≠ u := fun h => huv (h.symm.trans hiv)
      have hjv : j ≠ v := fun h => huv (hju.symm.trans h)
      rw [ite_eq_right' hiu, ite_eq_left' hiv, ite_eq_left' hju, ite_eq_right' hjv,
          ite_eq_right' h1, ite_eq_left' h2]
      omega
    · rw [ite_eq_right' h1, ite_eq_right' h2]
      simp only [Int.mul_zero, Int.add_zero]

theorem extract_three_elemE_from_cubic {m : Nat} {Gen : Mat m → Prop}
    (M : Mat m) (hM : DyadicLieSpan Gen M)
    (u v : Fin m) (huv : u ≠ v) (hH : DyadicLieSpan Gen (elemDiag u v)) :
    DyadicLieSpan Gen (matSmul (3 * M u v) (elemE u v)) := by
  have hc1 := DyadicLieSpan.comm hH hM
  have hc2 := DyadicLieSpan.comm hH hc1
  have hc3 := DyadicLieSpan.comm hH hc2
  have hcub := DyadicLieSpan.add hc3 (DyadicLieSpan.smul (-1) hc1)
  have hsub_eq :
      matAdd (matComm (elemDiag u v) (matComm (elemDiag u v) (matComm (elemDiag u v) M)))
             (matSmul (-1) (matComm (elemDiag u v) M)) =
      matSub (matComm (elemDiag u v) (matComm (elemDiag u v) (matComm (elemDiag u v) M)))
             (matComm (elemDiag u v) M) := by
    funext i j; dsimp only [matAdd, matSmul, matSub]; omega
  rw [hsub_eq, cubic_filter_elemDiag M u v huv] at hcub
  have hc4 := DyadicLieSpan.comm hH hcub
  rw [matComm_elemDiag_cubic_out u v huv] at hc4
  have hsum := DyadicLieSpan.add (DyadicLieSpan.smul 2 hcub) hc4
  have h24 :
      matAdd (matSmul 2 (matAdd (matSmul (6 * M u v) (elemE u v)) (matSmul (-6 * M v u) (elemE v u))))
             (matAdd (matSmul (2 * (6 * M u v)) (elemE u v)) (matSmul (-2 * (-6 * M v u)) (elemE v u))) =
      matSmul 2 (matSmul 2 (matSmul 2 (matSmul (3 * M u v) (elemE u v)))) := by
    funext i j; dsimp only [matAdd, matSmul, elemE]
    by_cases h1 : i = u ∧ j = v
    · rw [ite_eq_left' h1]
      by_cases h2 : i = v ∧ j = u
      · rw [ite_eq_left' h2]; omega
      · rw [ite_eq_right' h2]; omega
    · rw [ite_eq_right' h1]
      by_cases h2 : i = v ∧ j = u
      · rw [ite_eq_left' h2]; omega
      · rw [ite_eq_right' h2]; omega
  rw [h24] at hsum
  exact DyadicLieSpan.div2 (DyadicLieSpan.div2 (DyadicLieSpan.div2 hsum))

theorem extract_three_elemSym_from_cubic {m : Nat} {Gen : Mat m → Prop}
    (M : Mat m) (hM : DyadicLieSpan Gen M)
    (u v : Fin m) (huv : u ≠ v) (hH : DyadicLieSpan Gen (elemDiag u v))
    (hMuv : M u v = 1) (hMvu : M v u = 1) :
    DyadicLieSpan Gen (matSmul 3 (elemSym u v)) := by
  have hH' : DyadicLieSpan Gen (elemDiag v u) := by
    have hflip : matSmul (-1) (elemDiag u v) = elemDiag v u := by
      funext i j; dsimp only [matSmul, elemDiag, matSub]; omega
    rw [← hflip]; exact DyadicLieSpan.smul (-1) hH
  have h1 := extract_three_elemE_from_cubic M hM u v huv hH
  have h2 := extract_three_elemE_from_cubic M hM v u huv.symm hH'
  rw [hMuv, Int.mul_one] at h1
  rw [hMvu, Int.mul_one] at h2
  have hsum := DyadicLieSpan.add h1 h2
  have heq : matAdd (matSmul 3 (elemE u v)) (matSmul 3 (elemE v u)) = matSmul 3 (elemSym u v) := by
    funext i j; dsimp only [matAdd, matSmul, elemSym]; omega
  rw [heq] at hsum
  exact hsum

-- === [RANKJUMP-BLOCK 20B END] ===
-- === [RANKJUMP-BLOCK 21 START: Дихотомия индексов W_{n+1} и комбинатор склейки связности] ===

theorem workIdx_succ_cases (n : Nat) (hn : 2 ≤ n) (p : WorkIdx (n + 1)) :
    (∃ u : WorkIdx n, p = embedLower u) ∨
    (∃ u : WorkIdx n, p = embedUpper u) ∨
    p = eqLowIdx n (by omega) ∨
    p = eqHighIdx n (by omega) := by
  have hp_lt : p.val < workDim (n + 1) := p.isLt
  dsimp only [workDim] at hp_lt
  have h2n : 2 ^ (n + 1) = 2 ^ n + 2 ^ n := by rw [Nat.pow_succ, Nat.mul_two]
  have hp4 : 4 ≤ 2 ^ n := Nat.pow_le_pow_right (by decide : 1 ≤ 2) hn
  by_cases h1 : p.val < 2 ^ n - 2
  · exact Or.inl ⟨⟨p.val, h1⟩, Fin.ext rfl⟩
  · by_cases h2 : p.val = 2 ^ n - 2
    · exact Or.inr (Or.inr (Or.inl (Fin.ext h2)))
    · by_cases h3 : p.val = 2 ^ n - 1
      · exact Or.inr (Or.inr (Or.inr (Fin.ext h3)))
      · have hsub : p.val - 2 ^ n < workDim n := by dsimp only [workDim]; omega
        let u : WorkIdx n := ⟨p.val - 2 ^ n, hsub⟩
        exact Or.inr (Or.inl ⟨u, Fin.ext (by dsimp only [embedUpper, u]; omega)⟩)

theorem dyadic_reach_glue_succ (n : Nat) (hn : 2 ≤ n)
    {Gen : Mat (workDim (n + 1)) → Prop} (hne : ∃ G, Gen G)
    (hlow : ∀ u v : WorkIdx n, DyadicSkewReach Gen (embedLower u) (embedLower v))
    (hup : ∀ u v : WorkIdx n, DyadicSkewReach Gen (embedUpper u) (embedUpper v))
    {z₀ : WorkIdx n}
    (heq_low : DyadicSkewReach Gen (eqLowIdx n (by omega)) (embedLower z₀))
    (heq_high : DyadicSkewReach Gen (eqHighIdx n (by omega)) (embedUpper z₀))
    (hbridge : DyadicSkewReach Gen (embedLower z₀) (embedUpper z₀)) :
    ∀ p q : WorkIdx (n + 1), DyadicSkewReach Gen p q := by
  have hbase : ∀ p : WorkIdx (n + 1), DyadicSkewReach Gen p (embedLower z₀) := by
    intro p
    rcases workIdx_succ_cases n hn p with ⟨u, rfl⟩ | ⟨u, rfl⟩ | hlo | hhi
    · exact hlow u z₀
    · exact dyadic_reach_trans hne (hup u z₀) (dyadic_reach_symm hbridge)
    · rw [hlo]; exact heq_low
    · rw [hhi]; exact dyadic_reach_trans hne heq_high (dyadic_reach_symm hbridge)
  exact fun p q => dyadic_reach_trans hne (hbase p) (dyadic_reach_symm (hbase q))

-- === [RANKJUMP-BLOCK 21 END] ===

-- === [RANKJUMP-BLOCK 22A START: Экстракция тора Картана из изолированного дефекта] ===

private theorem matComm_elemSkew_zero_of_cross_zero {m : Nat} (Δ : Mat m) (u₀ v₀ : Fin m)
    (hrow_u : ∀ k : Fin m, Δ u₀ k = 0) (hcol_u : ∀ k : Fin m, Δ k u₀ = 0)
    (hrow_v : ∀ k : Fin m, Δ v₀ k = 0) (hcol_v : ∀ k : Fin m, Δ k v₀ = 0) :
    matComm Δ (elemSkew u₀ v₀) = fun _ _ => (0 : Int) := by
  funext i j; dsimp only [matComm, matSub, elemSkew]
  rw [matMul_sub_right Δ (elemE u₀ v₀) (elemE v₀ u₀),
      matMul_sub_left (elemE u₀ v₀) (elemE v₀ u₀) Δ]
  dsimp only [matSub]
  rw [matMul_elemE_right Δ u₀ v₀, matMul_elemE_right Δ v₀ u₀,
      matMul_elemE_left u₀ v₀ Δ, matMul_elemE_left v₀ u₀ Δ]
  have t1 : (if j = v₀ then Δ i u₀ else 0) = 0 := by
    by_cases h : j = v₀
    · rw [ite_eq_left' h]; exact hcol_u i
    · rw [ite_eq_right' h]
  have t2 : (if j = u₀ then Δ i v₀ else 0) = 0 := by
    by_cases h : j = u₀
    · rw [ite_eq_left' h]; exact hcol_v i
    · rw [ite_eq_right' h]
  have t3 : (if i = u₀ then Δ v₀ j else 0) = 0 := by
    by_cases h : i = u₀
    · rw [ite_eq_left' h]; exact hrow_v j
    · rw [ite_eq_right' h]
  have t4 : (if i = v₀ then Δ u₀ j else 0) = 0 := by
    by_cases h : i = v₀
    · rw [ite_eq_left' h]; exact hrow_u j
    · rw [ite_eq_right' h]
  rw [t1, t2, t3, t4]; decide

private theorem matMul_smul_left_22 {m : Nat} (c : Int) (A B : Mat m) :
    matMul (matSmul c A) B = matSmul c (matMul A B) := by
  funext i j; dsimp only [matMul, matSmul]
  have gen : ∀ (lim : Nat) (hl : lim ≤ m),
      Fin.foldl lim (fun acc (k : Fin lim) =>
        acc + (c * A i ⟨k.val, Nat.lt_of_lt_of_le k.isLt hl⟩) * B ⟨k.val, Nat.lt_of_lt_of_le k.isLt hl⟩ j) 0 =
      c * Fin.foldl lim (fun acc (k : Fin lim) =>
        acc + A i ⟨k.val, Nat.lt_of_lt_of_le k.isLt hl⟩ * B ⟨k.val, Nat.lt_of_lt_of_le k.isLt hl⟩ j) 0 := by
    intro lim; induction lim with
    | zero => intro _; exact (Int.mul_zero c).symm
    | succ d ih =>
      intro hl; rw [Fin.foldl_succ_last, Fin.foldl_succ_last]
      dsimp only [Fin.val_castSucc, Fin.val_last]
      rw [ih (Nat.le_of_succ_le hl), Int.mul_assoc, ← Int.mul_add]
  exact gen m (Nat.le_refl m)

private theorem matMul_smul_right_22 {m : Nat} (c : Int) (A B : Mat m) :
    matMul A (matSmul c B) = matSmul c (matMul A B) := by
  funext i j; dsimp only [matMul, matSmul]
  have gen : ∀ (lim : Nat) (hl : lim ≤ m),
      Fin.foldl lim (fun acc (k : Fin lim) =>
        acc + A i ⟨k.val, Nat.lt_of_lt_of_le k.isLt hl⟩ * (c * B ⟨k.val, Nat.lt_of_lt_of_le k.isLt hl⟩ j)) 0 =
      c * Fin.foldl lim (fun acc (k : Fin lim) =>
        acc + A i ⟨k.val, Nat.lt_of_lt_of_le k.isLt hl⟩ * B ⟨k.val, Nat.lt_of_lt_of_le k.isLt hl⟩ j) 0 := by
    intro lim; induction lim with
    | zero => intro _; exact (Int.mul_zero c).symm
    | succ d ih =>
      intro hl; rw [Fin.foldl_succ_last, Fin.foldl_succ_last]
      dsimp only [Fin.val_castSucc, Fin.val_last]
      rw [ih (Nat.le_of_succ_le hl), Int.mul_left_comm, ← Int.mul_add]
  exact gen m (Nat.le_refl m)

private theorem matComm_smul_left_22 {m : Nat} (c : Int) (A B : Mat m) :
    matComm (matSmul c A) B = matSmul c (matComm A B) := by
  dsimp only [matComm]; rw [matMul_smul_left_22, matMul_smul_right_22]
  funext i j; dsimp only [matSub, matSmul]; rw [Int.mul_sub]

theorem isolated_defect_comm_eq_diag {m : Nat} (M : Mat m)
    (u₀ v₀ : Fin m) (hne₀ : u₀ ≠ v₀) (α : Int)
    (hM_iso : ∀ a b : Fin m,
      (a = u₀ ∨ a = v₀ ∨ b = u₀ ∨ b = v₀) →
      M a b = matSmul α (elemSym u₀ v₀) a b) :
    matComm M (elemSkew u₀ v₀) = matSmul (-2 * α) (elemDiag u₀ v₀) := by
  let Δ : Mat m := matSub M (matSmul α (elemSym u₀ v₀))
  have hΔ_zero : matComm Δ (elemSkew u₀ v₀) = fun _ _ => (0 : Int) := by
    refine matComm_elemSkew_zero_of_cross_zero Δ u₀ v₀
      (fun k => ?_) (fun k => ?_) (fun k => ?_) (fun k => ?_)
    · dsimp only [Δ, matSub]; rw [hM_iso u₀ k (Or.inl rfl), Int.sub_self]
    · dsimp only [Δ, matSub]; rw [hM_iso k u₀ (Or.inr (Or.inr (Or.inl rfl))), Int.sub_self]
    · dsimp only [Δ, matSub]; rw [hM_iso v₀ k (Or.inr (Or.inl rfl)), Int.sub_self]
    · dsimp only [Δ, matSub]; rw [hM_iso k v₀ (Or.inr (Or.inr (Or.inr rfl))), Int.sub_self]
  have hM_decomp : M = matAdd (matSmul α (elemSym u₀ v₀)) Δ := by
    funext i j; dsimp only [Δ, matAdd, matSub]; omega
  rw [hM_decomp]
  have hlin : matComm (matAdd (matSmul α (elemSym u₀ v₀)) Δ) (elemSkew u₀ v₀) =
      matAdd (matComm (matSmul α (elemSym u₀ v₀)) (elemSkew u₀ v₀)) (matComm Δ (elemSkew u₀ v₀)) := by
    dsimp only [matComm]; rw [matMul_add_left, matMul_add_right]
    funext i j; dsimp only [matAdd, matSub]; omega
  rw [hlin, hΔ_zero, matComm_smul_left_22, comm_elemSym_elemSkew_diag u₀ v₀ hne₀]
  funext i j; dsimp only [matAdd, matSmul]; rw [← Int.mul_assoc, Int.mul_comm α (-2), Int.add_zero]

-- === [RANKJUMP-BLOCK 22A END] ===

-- === [RANKJUMP-BLOCK 22B START: Финальный критерий Шевалле, унитарный каскад и шаг n ≥ 4] ===

/-- Порождение косоэрмитова базиса Шевалле специальной унитарной алгебры Ли
    `su(m, ℤ[1/2, i]) = u(m, ℤ[1/2, i]) ∩ sl(m, ℤ[1/2, i])` в разложении Картана
    `su(m, ℤ[1/2, i]) ≅ so(m, ℤ[1/2]) ⊕ i · sym_0(m, ℤ[1/2])`. -/
def HasFullUnitaryCascade {m : Nat} (Gen : Mat m → Prop) : Prop :=
  (∀ u v : Fin m, u ≠ v → DyadicLieSpan Gen (elemSkew u v)) ∧
  (∀ u v : Fin m, u ≠ v → DyadicLieSpan Gen (elemSym u v)) ∧
  (∀ u v : Fin m, u ≠ v → DyadicLieSpan Gen (elemDiag u v)) ∧
  (∀ X : Mat m, DyadicLieSpan Gen X → matTrace X = 0)

/-- Объединённый индуктивный инвариант каскада `so(m) -> sl(m, ℤ[1/2]) -> su(m, ℤ[1/2, i])`. -/
def HasFullRankJumpCascade {m : Nat} (Gen : Mat m → Prop) : Prop :=
  HasFullChevalleySpan Gen ∧ HasFullUnitaryCascade Gen

theorem unitary_cascade_of_chevalley {m : Nat} {Gen : Mat m → Prop}
    (hchev : HasFullChevalleySpan Gen) : HasFullUnitaryCascade Gen := by
  rcases hchev with ⟨hE, hH, htr⟩
  refine ⟨fun u v huv => ?_, fun u v huv => ?_, hH, htr⟩
  · have hsum := DyadicLieSpan.add (hE u v huv) (DyadicLieSpan.smul (-1) (hE v u huv.symm))
    have heq : matAdd (elemE u v) (matSmul (-1) (elemE v u)) = elemSkew u v := by
      funext i j; dsimp only [matAdd, matSmul, elemSkew, matSub]; omega
    rw [heq] at hsum; exact hsum
  · exact DyadicLieSpan.add (hE u v huv) (hE v u huv.symm)

/-- Из полного базиса Шевалле автоматически следует глобальная связность вращений `so(m, ℤ[1/2])`. -/
theorem chevalley_implies_skew_reach {m : Nat} {Gen : Mat m → Prop}
    (hne : ∃ G, Gen G) (hchev : HasFullChevalleySpan Gen) :
    ∀ u v : Fin m, DyadicSkewReach Gen u v := by
  intro u v
  by_cases huv : u = v
  · rw [huv]; exact dyadic_reach_refl hne v
  · exact (unitary_cascade_of_chevalley hchev).1 u v huv

private theorem matComm_elemDiag_elemSkew {m : Nat} (u v : Fin m) (huv : u ≠ v) :
    matComm (elemDiag u v) (elemSkew u v) = matSmul 2 (elemSym u v) := by
  dsimp only [matComm, elemDiag, elemSkew]
  rw [matMul_sub_left (elemE u u) (elemE v v) (matSub (elemE u v) (elemE v u)),
      matMul_sub_right (elemE u u) (elemE u v) (elemE v u),
      matMul_sub_right (elemE v v) (elemE u v) (elemE v u),
      matMul_sub_left (elemE u v) (elemE v u) (matSub (elemE u u) (elemE v v)),
      matMul_sub_right (elemE u v) (elemE u u) (elemE v v),
      matMul_sub_right (elemE v u) (elemE u u) (elemE v v),
      matMul_elemE_eq u u v, matMul_elemE_ne u u v u huv,
      matMul_elemE_ne v v u v huv.symm, matMul_elemE_eq v v u,
      matMul_elemE_ne u v u u huv.symm, matMul_elemE_eq u v v,
      matMul_elemE_eq v u u, matMul_elemE_ne v u v v huv]
  funext i j; dsimp only [matAdd, matSub, matSmul, elemSym]; omega

/-- Безусловный критерий Шевалле для изолированного дефекта `M` с единичным масштабом. -/
theorem chevalley_from_isolated_defect {m : Nat} {Gen : Mat m → Prop}
    (hconn : ∀ u v : Fin m, DyadicSkewReach Gen u v)
    (M : Mat m) (hM : DyadicLieSpan Gen M)
    (u₀ v₀ : Fin m) (hne₀ : u₀ ≠ v₀)
    (hM_iso : ∀ a b : Fin m,
      (a = u₀ ∨ a = v₀ ∨ b = u₀ ∨ b = v₀) →
      M a b = matSmul 1 (elemSym u₀ v₀) a b)
    (htrace : ∀ G : Mat m, Gen G → matTrace G = 0) :
    HasFullChevalleySpan Gen := by
  have hc := DyadicLieSpan.comm hM (hconn u₀ v₀)
  rw [isolated_defect_comm_eq_diag M u₀ v₀ hne₀ 1 hM_iso] at hc
  have hpos : matSmul (-1) (matSmul (-2 * 1) (elemDiag u₀ v₀)) = matSmul 2 (elemDiag u₀ v₀) := by
    funext i j; dsimp only [matSmul]; omega
  have hH₀ : DyadicLieSpan Gen (elemDiag u₀ v₀) := by
    have hc2 := DyadicLieSpan.smul (-1) hc
    rw [hpos] at hc2; exact DyadicLieSpan.div2 hc2
  have hsym2 := DyadicLieSpan.comm hH₀ (hconn u₀ v₀)
  rw [matComm_elemDiag_elemSkew u₀ v₀ hne₀] at hsym2
  have hsym₀ : DyadicLieSpan Gen (elemSym u₀ v₀) := DyadicLieSpan.div2 hsym2
  obtain ⟨hE, hH⟩ := cartan_full_expansion hconn u₀ v₀ hne₀ hsym₀
  exact ⟨hE, hH, fun X hX => trace_zero_of_dyadicLieSpan htrace hX⟩

/-- Комбинатор индуктивного шага `n → n + 1` (при `n ≥ 4`): полный каскад `sl` и `su` для коцепи `T_{2,1}`. -/
theorem cohomological_rank_jump_succ_cascade (n : Nat) (hn : 4 ≤ n)
    (hlow : ∀ u v : WorkIdx n, DyadicSkewReach (CompressedGen (slTwistCochain (n + 1))) (embedLower u) (embedLower v))
    (hup : ∀ u v : WorkIdx n, DyadicSkewReach (CompressedGen (slTwistCochain (n + 1))) (embedUpper u) (embedUpper v))
    {z₀ : WorkIdx n}
    (heq_low : DyadicSkewReach (CompressedGen (slTwistCochain (n + 1))) (eqLowIdx n (by omega)) (embedLower z₀))
    (heq_high : DyadicSkewReach (CompressedGen (slTwistCochain (n + 1))) (eqHighIdx n (by omega)) (embedUpper z₀))
    (hbridge : DyadicSkewReach (CompressedGen (slTwistCochain (n + 1))) (embedLower z₀) (embedUpper z₀))
    (M : Mat (workDim (n + 1))) (hM : DyadicLieSpan (CompressedGen (slTwistCochain (n + 1))) M)
    (u₀ v₀ : WorkIdx (n + 1)) (hne₀ : u₀ ≠ v₀)
    (hM_iso : ∀ a b : WorkIdx (n + 1),
      (a = u₀ ∨ a = v₀ ∨ b = u₀ ∨ b = v₀) →
      M a b = matSmul 1 (elemSym u₀ v₀) a b) :
    HasFullRankJumpCascade (CompressedGen (slTwistCochain (n + 1))) := by
  have hconn := dyadic_reach_glue_succ n (by omega : 2 ≤ n)
    (compressedGen_nonempty (by omega : 1 ≤ n + 1) (slTwistCochain (n + 1)))
    hlow hup heq_low heq_high hbridge
  have hchev := chevalley_from_isolated_defect hconn M hM u₀ v₀ hne₀ hM_iso
    (fun G hG => by cases hG with
      | left a => exact trace_compressedL_zero (slTwistCochain (n + 1)) a
      | right b => exact trace_compressedR_zero (slTwistCochain (n + 1)) b)
  exact ⟨hchev, unitary_cascade_of_chevalley hchev⟩

-- === [RANKJUMP-BLOCK 22B END] ===
-- === [RANKJUMP-BLOCK 23A START: Индексы дефекта и неассоциативный коммутатор D_n] ===

private theorem sixteen_le_two_pow {n : Nat} (hn : 4 ≤ n) : 16 ≤ 2 ^ n :=
  Nat.pow_le_pow_right (by decide : 1 ≤ 2) hn

def defectU0 (n : Nat) (hn : 4 ≤ n) : WorkIdx n :=
  ⟨2, by have := sixteen_le_two_pow hn; dsimp only [workDim]; omega⟩

def defectV0 (n : Nat) (hn : 4 ≤ n) : WorkIdx n :=
  ⟨3, by have := sixteen_le_two_pow hn; dsimp only [workDim]; omega⟩

theorem defectU0_ne_defectV0 (n : Nat) (hn : 4 ≤ n) : defectU0 n hn ≠ defectV0 n hn := by
  intro h; have hv := congrArg Fin.val h; dsimp only [defectU0, defectV0] at hv; omega

def defectMat (n : Nat) (hn : 4 ≤ n) : Mat (workDim n) :=
  matComm (compressedR (slTwistCochain n) ⟨2, by omega⟩)
    (matComm (compressedL (slTwistCochain n) ⟨0, by omega⟩)
             (compressedR (slTwistCochain n) ⟨1, by omega⟩))

theorem defectMat_in_span (n : Nat) (hn : 4 ≤ n) :
    DyadicLieSpan (CompressedGen (slTwistCochain n)) (defectMat n hn) := by
  have _ := hn
  dsimp only [defectMat]
  exact DyadicLieSpan.comm
    (DyadicLieSpan.of_gen (CompressedGen.right ⟨2, by omega⟩))
    (DyadicLieSpan.comm
      (DyadicLieSpan.of_gen (CompressedGen.left ⟨0, by omega⟩))
      (DyadicLieSpan.of_gen (CompressedGen.right ⟨1, by omega⟩)))

-- === [RANKJUMP-BLOCK 23A END] ===
-- === [RANKJUMP-BLOCK 23B START: Локализация T_{2,1} на младшие 3 бита] ===

private theorem one_shiftLeft_lt_two_pow_three {a : Nat} (ha : a < 3) : 1 <<< a < 2 ^ 3 := by
  rw [Nat.shiftLeft_eq, Nat.one_mul]
  exact Nat.pow_lt_pow_right (by decide : 1 < 2) ha

private theorem xor_lt_eight_of_lt_three {a x : Nat} (ha : a < 3) (hx : x < 8) :
    ((1 <<< a) ^^^ x) < 8 := by
  have _ := hx
  have hlt : ((1 <<< a) ^^^ x) < 2 ^ 3 :=
    Nat.xor_lt_two_pow (one_shiftLeft_lt_two_pow_three ha) (by omega : x < 2 ^ 3)
  omega

private theorem lt_eight_of_xor_lt_eight {a x : Nat} (ha : a < 3) (hxor : ((1 <<< a) ^^^ x) < 8) :
    x < 8 := by
  have _ := hxor
  have h1 : (1 <<< a) ^^^ ((1 <<< a) ^^^ x) = x := by
    rw [← Nat.xor_assoc, Nat.xor_self, Nat.zero_xor]
  have hlt : (1 <<< a) ^^^ ((1 <<< a) ^^^ x) < 2 ^ 3 :=
    Nat.xor_lt_two_pow (one_shiftLeft_lt_two_pow_three ha) (by omega : ((1 <<< a) ^^^ x) < 2 ^ 3)
  rw [h1] at hlt
  omega

private theorem testBit_one_succ (m : Nat) : (1 : Nat).testBit (m + 1) = false := by
  have h1 : 1 ≤ m + 1 := Nat.succ_le_succ (Nat.zero_le m)
  have hpow : 2 ^ 1 ≤ 2 ^ (m + 1) := Nat.pow_le_pow_right (by decide : 1 ≤ 2) h1
  rw [Nat.testBit_eq_decide_div_mod_eq,
      Nat.div_eq_of_lt (Nat.lt_of_lt_of_le (by decide : 1 < 2 ^ 1) hpow)]
  rfl

private theorem and_seven_shr_and_one (z s : Nat) (hs : s < 3) :
    ((z &&& 7) >>> s) &&& 1 = (z >>> s) &&& 1 := by
  apply Nat.eq_of_testBit_eq; intro k
  rw [Nat.testBit_and, Nat.testBit_and, Nat.testBit_shiftRight, Nat.testBit_shiftRight, Nat.testBit_and]
  cases k with
  | zero =>
    rw [Nat.add_zero]
    have h7 : (7 : Nat).testBit s = true := by
      rcases (by omega : s = 0 ∨ s = 1 ∨ s = 2) with rfl | rfl | rfl <;> decide
    rw [h7, Bool.and_true]
  | succ m => rw [testBit_one_succ m, Bool.and_false, Bool.and_false]

private theorem slTwistCochain_mod8 {n : Nat} (x y : CubeIdx n) :
    slTwistCochain n x y =
      let x3 := x.val &&& 7
      let y3 := y.val &&& 7
      let b0 := (x3 &&& 1) &&& (y3 &&& 1)
      let b1 := (x3 &&& 1) &&& ((y3 >>> 1) &&& 1) &&& ((y3 >>> 2) &&& 1)
      if (b0 ^^^ b1) = 1 then -1 else 1 := by
  dsimp only [slTwistCochain]
  have hx0 : (x.val &&& 7) &&& 1 = x.val &&& 1 := and_seven_shr_and_one x.val 0 (by omega)
  have hy0 : (y.val &&& 7) &&& 1 = y.val &&& 1 := and_seven_shr_and_one y.val 0 (by omega)
  rw [hx0, hy0, and_seven_shr_and_one y.val 1 (by omega), and_seven_shr_and_one y.val 2 (by omega)]

-- === [RANKJUMP-BLOCK 23C START: Обрезка Fin.foldl до 7 элементов и изоляция блока {0..6}] ===

private theorem foldl_trunc_seven {m : Nat} (hm : 7 ≤ m) (f : Fin m → Int)
    (hz : ∀ k : Fin m, 7 ≤ k.val → f k = 0) :
    Fin.foldl m (fun acc k => acc + f k) 0 =
      f ⟨0, by omega⟩ + f ⟨1, by omega⟩ + f ⟨2, by omega⟩ +
      f ⟨3, by omega⟩ + f ⟨4, by omega⟩ + f ⟨5, by omega⟩ + f ⟨6, by omega⟩ := by
  have _ := hm
  let spec : Nat → Int
    | 0 => 0
    | 1 => f ⟨0, by omega⟩
    | 2 => f ⟨0, by omega⟩ + f ⟨1, by omega⟩
    | 3 => f ⟨0, by omega⟩ + f ⟨1, by omega⟩ + f ⟨2, by omega⟩
    | 4 => f ⟨0, by omega⟩ + f ⟨1, by omega⟩ + f ⟨2, by omega⟩ + f ⟨3, by omega⟩
    | 5 => f ⟨0, by omega⟩ + f ⟨1, by omega⟩ + f ⟨2, by omega⟩ + f ⟨3, by omega⟩ + f ⟨4, by omega⟩
    | 6 => f ⟨0, by omega⟩ + f ⟨1, by omega⟩ + f ⟨2, by omega⟩ + f ⟨3, by omega⟩ + f ⟨4, by omega⟩ + f ⟨5, by omega⟩
    | _ + 7 => f ⟨0, by omega⟩ + f ⟨1, by omega⟩ + f ⟨2, by omega⟩ + f ⟨3, by omega⟩ + f ⟨4, by omega⟩ + f ⟨5, by omega⟩ + f ⟨6, by omega⟩
  have gen : ∀ (lim : Nat) (hl : lim ≤ m),
      Fin.foldl lim (fun acc (k : Fin lim) => acc + f ⟨k.val, Nat.lt_of_lt_of_le k.isLt hl⟩) 0 = spec lim := by
    intro lim; induction lim with
    | zero => intro _; rfl
    | succ d ih =>
      intro hl; rw [Fin.foldl_succ_last]; dsimp only [Fin.val_castSucc, Fin.val_last]
      rw [ih (Nat.le_of_succ_le hl)]
      cases d with
      | zero => exact Int.zero_add _
      | succ d1 =>
        cases d1 with
        | zero => rfl
        | succ d2 =>
          cases d2 with
          | zero => rfl
          | succ d3 =>
            cases d3 with
            | zero => rfl
            | succ d4 =>
              cases d4 with
              | zero => rfl
              | succ d5 =>
                cases d5 with
                | zero => rfl
                | succ d6 =>
                  cases d6 with
                  | zero => rfl
                  | succ d7 =>
                    have hge7 : 7 ≤ (⟨d7 + 7, hl⟩ : Fin m).val := Nat.le_add_left 7 d7
                    rw [hz ⟨d7 + 7, hl⟩ hge7, Int.add_zero]
  have hm7 : m = (m - 7) + 7 := by omega
  have hspec : spec m =
      f ⟨0, by omega⟩ + f ⟨1, by omega⟩ + f ⟨2, by omega⟩ +
      f ⟨3, by omega⟩ + f ⟨4, by omega⟩ + f ⟨5, by omega⟩ + f ⟨6, by omega⟩ :=
    congrArg spec hm7
  exact (gen m (Nat.le_refl m)).trans hspec

private theorem compressedL_block7_row_zero {n : Nat} (a : Fin n) (ha : a.val < 3)
    (i k : WorkIdx n) (hi : i.val < 7) (hk : 7 ≤ k.val) :
    compressedL (slTwistCochain n) a i k = 0 := by
  dsimp only [compressedL]; apply ite_eq_right; intro hxor
  have hi7 : i.val < 7 := hi
  have hk7 : 7 ≤ k.val := hk
  have hlt8 : (1 <<< a.val) ^^^ (k.val + 1) < 8 := by rw [hxor]; omega
  have hk8 : k.val + 1 < 8 := lt_eight_of_xor_lt_eight ha hlt8
  omega

private theorem compressedR_block7_row_zero {n : Nat} (b : Fin n) (hb : b.val < 3)
    (i k : WorkIdx n) (hi : i.val < 7) (hk : 7 ≤ k.val) :
    compressedR (slTwistCochain n) b i k = 0 := by
  dsimp only [compressedR]; apply ite_eq_right; intro hxor
  rw [Nat.xor_comm] at hxor
  have hi7 : i.val < 7 := hi
  have hk7 : 7 ≤ k.val := hk
  have hlt8 : (1 <<< b.val) ^^^ (k.val + 1) < 8 := by rw [hxor]; omega
  have hk8 : k.val + 1 < 8 := lt_eight_of_xor_lt_eight hb hlt8
  omega

-- === [RANKJUMP-BLOCK 23D START: Зануление столбцов вне {0..6}, блочная замкнутость и 7x7 проекция] ===

private theorem compressedL_block7_col_zero {n : Nat} (a : Fin n) (ha : a.val < 3)
    (k j : WorkIdx n) (hk : 7 ≤ k.val) (hj : j.val < 7) :
    compressedL (slTwistCochain n) a k j = 0 := by
  dsimp only [compressedL]; apply ite_eq_right; intro hxor
  have hk7 : 7 ≤ k.val := hk
  have hj7 : j.val < 7 := hj
  have hlt8 : (1 <<< a.val) ^^^ (j.val + 1) < 8 :=
    xor_lt_eight_of_lt_three ha (by omega : j.val + 1 < 8)
  rw [hxor] at hlt8
  omega

private theorem compressedR_block7_col_zero {n : Nat} (b : Fin n) (hb : b.val < 3)
    (k j : WorkIdx n) (hk : 7 ≤ k.val) (hj : j.val < 7) :
    compressedR (slTwistCochain n) b k j = 0 := by
  dsimp only [compressedR]; apply ite_eq_right; intro hxor
  rw [Nat.xor_comm] at hxor
  have hk7 : 7 ≤ k.val := hk
  have hj7 : j.val < 7 := hj
  have hlt8 : (1 <<< b.val) ^^^ (j.val + 1) < 8 :=
    xor_lt_eight_of_lt_three hb (by omega : j.val + 1 < 8)
  rw [hxor] at hlt8
  omega

private theorem matMul_block7_row_zero {m : Nat} (A B : Mat m)
    (hAz : ∀ i k : Fin m, i.val < 7 → 7 ≤ k.val → A i k = 0)
    (hBz : ∀ i k : Fin m, i.val < 7 → 7 ≤ k.val → B i k = 0)
    (i k : Fin m) (hi : i.val < 7) (hk : 7 ≤ k.val) :
    matMul A B i k = 0 := by
  dsimp only [matMul]; apply foldl_zero_int; intro r
  by_cases hr : r.val < 7
  · rw [hBz r k hr hk, Int.mul_zero]
  · rw [hAz i r hi (by omega), Int.zero_mul]

private theorem matMul_block7_col_zero {m : Nat} (A B : Mat m)
    (hAz : ∀ k j : Fin m, 7 ≤ k.val → j.val < 7 → A k j = 0)
    (hBz : ∀ k j : Fin m, 7 ≤ k.val → j.val < 7 → B k j = 0)
    (k j : Fin m) (hk : 7 ≤ k.val) (hj : j.val < 7) :
    matMul A B k j = 0 := by
  dsimp only [matMul]; apply foldl_zero_int; intro r
  by_cases hr : r.val < 7
  · rw [hAz k r hk hr, Int.zero_mul]
  · rw [hBz r j (by omega) hj, Int.mul_zero]

private theorem matComm_block7_row_zero {m : Nat} (A B : Mat m)
    (hAz : ∀ i k : Fin m, i.val < 7 → 7 ≤ k.val → A i k = 0)
    (hBz : ∀ i k : Fin m, i.val < 7 → 7 ≤ k.val → B i k = 0)
    (i k : Fin m) (hi : i.val < 7) (hk : 7 ≤ k.val) :
    matComm A B i k = 0 := by
  dsimp only [matComm, matSub]
  rw [matMul_block7_row_zero A B hAz hBz i k hi hk,
      matMul_block7_row_zero B A hBz hAz i k hi hk, Int.sub_self]

private theorem matComm_block7_col_zero {m : Nat} (A B : Mat m)
    (hAz : ∀ k j : Fin m, 7 ≤ k.val → j.val < 7 → A k j = 0)
    (hBz : ∀ k j : Fin m, 7 ≤ k.val → j.val < 7 → B k j = 0)
    (k j : Fin m) (hk : 7 ≤ k.val) (hj : j.val < 7) :
    matComm A B k j = 0 := by
  dsimp only [matComm, matSub]
  rw [matMul_block7_col_zero A B hAz hBz k j hk hj,
      matMul_block7_col_zero B A hBz hAz k j hk hj, Int.sub_self]

-- === [RANKJUMP-BLOCK 23E START: Ограничение умножения и коммутатора на 7x7 блок {0..6}] ===

private theorem matMul_block7_restrict {m : Nat} (hm : 7 ≤ m) (A B : Mat m) (A7 B7 : Mat 7)
    (hAz : ∀ i k : Fin m, i.val < 7 → 7 ≤ k.val → A i k = 0)
    (hA7 : ∀ i j : Fin 7, A ⟨i.val, Nat.lt_of_lt_of_le i.isLt hm⟩ ⟨j.val, Nat.lt_of_lt_of_le j.isLt hm⟩ = A7 i j)
    (hB7 : ∀ i j : Fin 7, B ⟨i.val, Nat.lt_of_lt_of_le i.isLt hm⟩ ⟨j.val, Nat.lt_of_lt_of_le j.isLt hm⟩ = B7 i j)
    (i j : Fin 7) :
    matMul A B ⟨i.val, Nat.lt_of_lt_of_le i.isLt hm⟩ ⟨j.val, Nat.lt_of_lt_of_le j.isLt hm⟩ = matMul A7 B7 i j := by
  dsimp only [matMul]
  rw [foldl_trunc_seven hm _ (fun k hk => by rw [hAz _ k i.isLt hk, Int.zero_mul])]
  rw [foldl_trunc_seven (Nat.le_refl 7) _ (fun k hk => absurd k.isLt (by omega))]
  rw [hA7 i ⟨0, by decide⟩, hB7 ⟨0, by decide⟩ j, hA7 i ⟨1, by decide⟩, hB7 ⟨1, by decide⟩ j,
      hA7 i ⟨2, by decide⟩, hB7 ⟨2, by decide⟩ j, hA7 i ⟨3, by decide⟩, hB7 ⟨3, by decide⟩ j,
      hA7 i ⟨4, by decide⟩, hB7 ⟨4, by decide⟩ j, hA7 i ⟨5, by decide⟩, hB7 ⟨5, by decide⟩ j,
      hA7 i ⟨6, by decide⟩, hB7 ⟨6, by decide⟩ j]

private theorem matComm_block7_restrict {m : Nat} (hm : 7 ≤ m) (A B : Mat m) (A7 B7 : Mat 7)
    (hAz : ∀ i k : Fin m, i.val < 7 → 7 ≤ k.val → A i k = 0)
    (hBz : ∀ i k : Fin m, i.val < 7 → 7 ≤ k.val → B i k = 0)
    (hA7 : ∀ i j : Fin 7, A ⟨i.val, Nat.lt_of_lt_of_le i.isLt hm⟩ ⟨j.val, Nat.lt_of_lt_of_le j.isLt hm⟩ = A7 i j)
    (hB7 : ∀ i j : Fin 7, B ⟨i.val, Nat.lt_of_lt_of_le i.isLt hm⟩ ⟨j.val, Nat.lt_of_lt_of_le j.isLt hm⟩ = B7 i j)
    (i j : Fin 7) :
    matComm A B ⟨i.val, Nat.lt_of_lt_of_le i.isLt hm⟩ ⟨j.val, Nat.lt_of_lt_of_le j.isLt hm⟩ = matComm A7 B7 i j := by
  dsimp only [matComm, matSub]
  rw [matMul_block7_restrict hm A B A7 B7 hAz hA7 hB7 i j,
      matMul_block7_restrict hm B A B7 A7 hBz hB7 hA7 i j]

private theorem compressedL_block7_val {n : Nat} (hn : 4 ≤ n) (a : Fin n) (i j : Fin 7) :
    let hm : 7 ≤ workDim n := by have := sixteen_le_two_pow hn; dsimp only [workDim]; omega
    compressedL (slTwistCochain n) a ⟨i.val, Nat.lt_of_lt_of_le i.isLt hm⟩
      ⟨j.val, Nat.lt_of_lt_of_le j.isLt hm⟩ =
      if ((1 <<< a.val) ^^^ (j.val + 1)) = i.val + 1 then
        let x3 := (1 <<< a.val) &&& 7
        let y3 := (j.val + 1) &&& 7
        let b0 := (x3 &&& 1) &&& (y3 &&& 1)
        let b1 := (x3 &&& 1) &&& ((y3 >>> 1) &&& 1) &&& ((y3 >>> 2) &&& 1)
        if (b0 ^^^ b1) = 1 then -1 else 1
      else 0 := by
  intro hm; dsimp only [compressedL]
  by_cases hcond : ((1 <<< a.val) ^^^ (j.val + 1)) = i.val + 1
  · rw [ite_eq_left hcond, ite_eq_left hcond, slTwistCochain_mod8]; rfl
  · rw [ite_eq_right hcond, ite_eq_right hcond]

private theorem compressedR_block7_val {n : Nat} (hn : 4 ≤ n) (b : Fin n) (i j : Fin 7) :
    let hm : 7 ≤ workDim n := by have := sixteen_le_two_pow hn; dsimp only [workDim]; omega
    compressedR (slTwistCochain n) b ⟨i.val, Nat.lt_of_lt_of_le i.isLt hm⟩
      ⟨j.val, Nat.lt_of_lt_of_le j.isLt hm⟩ =
      if ((j.val + 1) ^^^ (1 <<< b.val)) = i.val + 1 then
        let x3 := (j.val + 1) &&& 7
        let y3 := (1 <<< b.val) &&& 7
        let b0 := (x3 &&& 1) &&& (y3 &&& 1)
        let b1 := (x3 &&& 1) &&& ((y3 >>> 1) &&& 1) &&& ((y3 >>> 2) &&& 1)
        if (b0 ^^^ b1) = 1 then -1 else 1
      else 0 := by
  intro hm; dsimp only [compressedR]
  by_cases hcond : ((j.val + 1) ^^^ (1 <<< b.val)) = i.val + 1
  · rw [ite_eq_left hcond, ite_eq_left hcond, slTwistCochain_mod8]; rfl
  · rw [ite_eq_right hcond, ite_eq_right hcond]

-- === [RANKJUMP-BLOCK 23F START: Конечная 7x7 модель единичного дефекта S_{5,3}] ===

private def r1Model7 : Mat 7 := fun i j =>
  if ((j.val + 1) ^^^ (1 <<< 1)) = i.val + 1 then
    let x3 := (j.val + 1) &&& 7; let y3 := (1 <<< 1) &&& 7
    if (((x3 &&& 1) &&& (y3 &&& 1)) ^^^ ((x3 &&& 1) &&& ((y3 >>> 1) &&& 1) &&& ((y3 >>> 2) &&& 1))) = 1 then -1 else 1
  else 0

private def r2Model7 : Mat 7 := fun i j =>
  if ((j.val + 1) ^^^ (1 <<< 2)) = i.val + 1 then
    let x3 := (j.val + 1) &&& 7; let y3 := (1 <<< 2) &&& 7
    if (((x3 &&& 1) &&& (y3 &&& 1)) ^^^ ((x3 &&& 1) &&& ((y3 >>> 1) &&& 1) &&& ((y3 >>> 2) &&& 1))) = 1 then -1 else 1
  else 0

private def sym53Model7 : Mat 7 :=
  matComm r2Model7 (matComm r2Model7 r1Model7)

private theorem sym53Model7_cross_spec (i j : Fin 7)
    (h : i = ⟨5, by decide⟩ ∨ i = ⟨3, by decide⟩ ∨ j = ⟨5, by decide⟩ ∨ j = ⟨3, by decide⟩) :
    sym53Model7 i j = matSmul 1 (elemSym ⟨5, by decide⟩ ⟨3, by decide⟩) i j := by
  rcases h with rfl | rfl | rfl | rfl
  · revert j; decide
  · revert j; decide
  · revert i; decide
  · revert i; decide

-- === [RANKJUMP-BLOCK 23G-1 START: Дефект S_{5,3} и обнуление строк/столбцов вне {0..6}] ===

def defectU5 (n : Nat) (hn : 4 ≤ n) : WorkIdx n :=
  ⟨5, by have := sixteen_le_two_pow hn; dsimp only [workDim]; omega⟩

def defectV3 (n : Nat) (hn : 4 ≤ n) : WorkIdx n :=
  ⟨3, by have := sixteen_le_two_pow hn; dsimp only [workDim]; omega⟩

theorem defectU5_ne_defectV3 (n : Nat) (hn : 4 ≤ n) : defectU5 n hn ≠ defectV3 n hn := by
  intro h; have hv := congrArg Fin.val h; dsimp only [defectU5, defectV3] at hv; omega

def sym53DefectMat (n : Nat) (hn : 4 ≤ n) : Mat (workDim n) :=
  let R1 := compressedR (slTwistCochain n) ⟨1, by omega⟩
  let R2 := compressedR (slTwistCochain n) ⟨2, by omega⟩
  matComm R2 (matComm R2 R1)

theorem sym53DefectMat_in_span (n : Nat) (hn : 4 ≤ n) :
    DyadicLieSpan (CompressedGen (slTwistCochain n)) (sym53DefectMat n hn) := by
  dsimp only [sym53DefectMat]
  exact DyadicLieSpan.comm (DyadicLieSpan.of_gen (CompressedGen.right ⟨2, by omega⟩))
    (DyadicLieSpan.comm (DyadicLieSpan.of_gen (CompressedGen.right ⟨2, by omega⟩))
                        (DyadicLieSpan.of_gen (CompressedGen.right ⟨1, by omega⟩)))

private theorem sym53DefectMat_row_zero (n : Nat) (hn : 4 ≤ n)
    (i k : WorkIdx n) (hi : i.val < 7) (hk : 7 ≤ k.val) :
    sym53DefectMat n hn i k = 0 := by
  dsimp only [sym53DefectMat]
  exact matComm_block7_row_zero _ _ (compressedR_block7_row_zero ⟨2, by omega⟩ (by dsimp only; omega))
    (matComm_block7_row_zero _ _ (compressedR_block7_row_zero ⟨2, by omega⟩ (by dsimp only; omega))
      (compressedR_block7_row_zero ⟨1, by omega⟩ (by dsimp only; omega))) i k hi hk

private theorem sym53DefectMat_col_zero (n : Nat) (hn : 4 ≤ n)
    (k j : WorkIdx n) (hk : 7 ≤ k.val) (hj : j.val < 7) :
    sym53DefectMat n hn k j = 0 := by
  dsimp only [sym53DefectMat]
  exact matComm_block7_col_zero _ _ (compressedR_block7_col_zero ⟨2, by omega⟩ (by dsimp only; omega))
    (matComm_block7_col_zero _ _ (compressedR_block7_col_zero ⟨2, by omega⟩ (by dsimp only; omega))
      (compressedR_block7_col_zero ⟨1, by omega⟩ (by dsimp only; omega))) k j hk hj

-- === [RANKJUMP-BLOCK 23G-2 START: Проекция sym53DefectMat на 7x7 блок {0..6}] ===

private theorem sym53DefectMat_block7_val (n : Nat) (hn : 4 ≤ n) (i j : Fin 7) :
    let hm : 7 ≤ workDim n := by have := sixteen_le_two_pow hn; dsimp only [workDim]; omega
    sym53DefectMat n hn ⟨i.val, Nat.lt_of_lt_of_le i.isLt hm⟩
      ⟨j.val, Nat.lt_of_lt_of_le j.isLt hm⟩ = sym53Model7 i j := by
  intro hm; dsimp only [sym53DefectMat, sym53Model7]
  have hR1 : ∀ p q : Fin 7, compressedR (slTwistCochain n) ⟨1, by omega⟩
      ⟨p.val, Nat.lt_of_lt_of_le p.isLt hm⟩ ⟨q.val, Nat.lt_of_lt_of_le q.isLt hm⟩ = r1Model7 p q :=
    fun p q => compressedR_block7_val hn ⟨1, by omega⟩ p q
  have hR2 : ∀ p q : Fin 7, compressedR (slTwistCochain n) ⟨2, by omega⟩
      ⟨p.val, Nat.lt_of_lt_of_le p.isLt hm⟩ ⟨q.val, Nat.lt_of_lt_of_le q.isLt hm⟩ = r2Model7 p q :=
    fun p q => compressedR_block7_val hn ⟨2, by omega⟩ p q
  have hR21 : ∀ p q : Fin 7,
      matComm (compressedR (slTwistCochain n) ⟨2, by omega⟩)
              (compressedR (slTwistCochain n) ⟨1, by omega⟩)
        ⟨p.val, Nat.lt_of_lt_of_le p.isLt hm⟩ ⟨q.val, Nat.lt_of_lt_of_le q.isLt hm⟩ =
      matComm r2Model7 r1Model7 p q :=
    fun p q => matComm_block7_restrict hm _ _ r2Model7 r1Model7
      (compressedR_block7_row_zero ⟨2, by omega⟩ (by dsimp only; omega))
      (compressedR_block7_row_zero ⟨1, by omega⟩ (by dsimp only; omega)) hR2 hR1 p q
  exact matComm_block7_restrict hm _ _ r2Model7 (matComm r2Model7 r1Model7)
    (compressedR_block7_row_zero ⟨2, by omega⟩ (by dsimp only; omega))
    (matComm_block7_row_zero _ _ (compressedR_block7_row_zero ⟨2, by omega⟩ (by dsimp only; omega))
      (compressedR_block7_row_zero ⟨1, by omega⟩ (by dsimp only; omega))) hR2 hR21 i j


-- === [RANKJUMP-BLOCK 23G-3 START: Изоляция дефекта на WorkIdx n и вывод каскада] ===

private theorem smul_one_elemSym_apply {m : Nat} (u v i j : Fin m) :
    matSmul 1 (elemSym u v) i j =
      (if i.val = u.val ∧ j.val = v.val then 1 else 0) +
      (if i.val = v.val ∧ j.val = u.val then 1 else 0) := by
  dsimp only [matSmul, elemSym, matAdd, elemE]; simp only [Fin.ext_iff, Int.one_mul]

private theorem smul_one_elemSym_zero_of_ge7 {m : Nat} (u v i j : Fin m)
    (hu : u.val < 7) (hv : v.val < 7) (hij : 7 ≤ i.val ∨ 7 ≤ j.val) :
    matSmul 1 (elemSym u v) i j = 0 := by
  rw [smul_one_elemSym_apply, ite_eq_right (by omega), ite_eq_right (by omega), Int.add_zero]

theorem sym53DefectMat_iso (n : Nat) (hn : 4 ≤ n) (a b : WorkIdx n)
    (h : a = defectU5 n hn ∨ a = defectV3 n hn ∨ b = defectU5 n hn ∨ b = defectV3 n hn) :
    sym53DefectMat n hn a b = matSmul 1 (elemSym (defectU5 n hn) (defectV3 n hn)) a b := by
  rcases h with rfl | rfl | rfl | rfl
  · by_cases hb : b.val < 7
    · have h1 := (sym53DefectMat_block7_val n hn ⟨5, by decide⟩ ⟨b.val, hb⟩).trans
        (sym53Model7_cross_spec ⟨5, by decide⟩ ⟨b.val, hb⟩ (Or.inl rfl))
      rw [smul_one_elemSym_apply] at h1; rw [smul_one_elemSym_apply]; exact h1
    · rw [sym53DefectMat_row_zero n hn _ b (by dsimp only [defectU5]; omega) (by omega),
          smul_one_elemSym_zero_of_ge7 _ _ _ b (by dsimp only [defectU5]; omega) (by dsimp only [defectV3]; omega) (Or.inr (by omega))]
  · by_cases hb : b.val < 7
    · have h1 := (sym53DefectMat_block7_val n hn ⟨3, by decide⟩ ⟨b.val, hb⟩).trans
        (sym53Model7_cross_spec ⟨3, by decide⟩ ⟨b.val, hb⟩ (Or.inr (Or.inl rfl)))
      rw [smul_one_elemSym_apply] at h1; rw [smul_one_elemSym_apply]; exact h1
    · rw [sym53DefectMat_row_zero n hn _ b (by dsimp only [defectV3]; omega) (by omega),
          smul_one_elemSym_zero_of_ge7 _ _ _ b (by dsimp only [defectU5]; omega) (by dsimp only [defectV3]; omega) (Or.inr (by omega))]
  · by_cases ha : a.val < 7
    · have h1 := (sym53DefectMat_block7_val n hn ⟨a.val, ha⟩ ⟨5, by decide⟩).trans
        (sym53Model7_cross_spec ⟨a.val, ha⟩ ⟨5, by decide⟩ (Or.inr (Or.inr (Or.inl rfl))))
      rw [smul_one_elemSym_apply] at h1; rw [smul_one_elemSym_apply]; exact h1
    · rw [sym53DefectMat_col_zero n hn a _ (by omega) (by dsimp only [defectU5]; omega),
          smul_one_elemSym_zero_of_ge7 _ _ a _ (by dsimp only [defectU5]; omega) (by dsimp only [defectV3]; omega) (Or.inl (by omega))]
  · by_cases ha : a.val < 7
    · have h1 := (sym53DefectMat_block7_val n hn ⟨a.val, ha⟩ ⟨3, by decide⟩).trans
        (sym53Model7_cross_spec ⟨a.val, ha⟩ ⟨3, by decide⟩ (Or.inr (Or.inr (Or.inr rfl))))
      rw [smul_one_elemSym_apply] at h1; rw [smul_one_elemSym_apply]; exact h1
    · rw [sym53DefectMat_col_zero n hn a _ (by omega) (by dsimp only [defectV3]; omega),
          smul_one_elemSym_zero_of_ge7 _ _ a _ (by dsimp only [defectU5]; omega) (by dsimp only [defectV3]; omega) (Or.inl (by omega))]

theorem rank_jump_cascade_of_skew_reach (n : Nat) (hn : 4 ≤ n)
    (hconn : ∀ u v : WorkIdx n, DyadicSkewReach (CompressedGen (slTwistCochain n)) u v) :
    HasFullRankJumpCascade (CompressedGen (slTwistCochain n)) := by
  have hchev := chevalley_from_isolated_defect hconn
    (sym53DefectMat n hn) (sym53DefectMat_in_span n hn)
    (defectU5 n hn) (defectV3 n hn) (defectU5_ne_defectV3 n hn)
    (sym53DefectMat_iso n hn)
    (fun G hG => by cases hG with
      | left a => exact trace_compressedL_zero (slTwistCochain n) a
      | right b => exact trace_compressedR_zero (slTwistCochain n) b)
  exact ⟨hchev, unitary_cascade_of_chevalley hchev⟩

-- === [RANKJUMP-BLOCK 24A-1 START: Побитовые леммы и старший левый сдвиг L_n] ===

theorem xor_two_pow_of_lt {n y : Nat} (hy : y < 2 ^ n) :
    (2 ^ n) ^^^ y = y + 2 ^ n := by
  rw [Nat.xor_comm, ← add_two_pow_eq_xor hy]

theorem xor_two_pow_add_two_pow {n y : Nat} (hy : y < 2 ^ n) :
    (2 ^ n) ^^^ (y + 2 ^ n) = y := by
  rw [add_two_pow_eq_xor hy, Nat.xor_comm y (2 ^ n), ← Nat.xor_assoc, Nat.xor_self, Nat.zero_xor]

theorem two_pow_and_one_zero {n : Nat} (hn : 1 ≤ n) : (2 ^ n) &&& 1 = 0 := by
  have hsub : n = (n - 1) + 1 := by omega
  have h0 := and_one_add_two_pow_succ 0 (n - 1)
  rw [← hsub, Nat.zero_add] at h0; exact h0

theorem sl_compressedL_top_apply {n : Nat} (hn : 1 ≤ n) (i j : WorkIdx (n + 1)) :
    let top : Fin (n + 1) := ⟨n, Nat.lt_succ_self n⟩
    compressedL (slTwistCochain (n + 1)) top i j =
      if ((2 ^ n) ^^^ (j.val + 1)) = i.val + 1 then 1 else 0 := by
  intro top; dsimp only [compressedL, top, basisCubeIdx, workToCubeIdx]
  have hsh : 1 <<< n = 2 ^ n := by rw [Nat.shiftLeft_eq, Nat.one_mul]
  by_cases hcond : ((1 <<< n) ^^^ (j.val + 1)) = i.val + 1
  · have hcond' : ((2 ^ n) ^^^ (j.val + 1)) = i.val + 1 := by rwa [← hsh]
    rw [ite_eq_left hcond, ite_eq_left hcond']
    have hfin : (⟨1 <<< n, one_shiftLeft_lt_two_pow (Nat.lt_succ_self n)⟩ : CubeIdx (n + 1)) =
        ⟨2 ^ n, two_pow_lt_two_pow_succ n⟩ := Fin.ext hsh
    refine (congrArg (fun x => slTwistCochain (n + 1) x _) hfin).trans ?_
    dsimp only [slTwistCochain]; rw [two_pow_and_one_zero hn]; simp only [Nat.zero_and, Nat.zero_xor]; rfl
  · have hcond' : ((2 ^ n) ^^^ (j.val + 1)) ≠ i.val + 1 := by rwa [← hsh]
    rw [ite_eq_right hcond, ite_eq_right hcond']

-- === [RANKJUMP-BLOCK 24A-2 START: Старший правый сдвиг R_n в W_{n+1}] ===

theorem sl_compressedR_top_apply {n : Nat} (hn : 4 ≤ n) (i j : WorkIdx (n + 1)) :
    let top : Fin (n + 1) := ⟨n, Nat.lt_succ_self n⟩
    compressedR (slTwistCochain (n + 1)) top i j =
      if ((j.val + 1) ^^^ (2 ^ n)) = i.val + 1 then 1 else 0 := by
  intro top; dsimp only [compressedR, top, basisCubeIdx, workToCubeIdx]
  have hsh : 1 <<< n = 2 ^ n := by rw [Nat.shiftLeft_eq, Nat.one_mul]
  by_cases hcond : ((j.val + 1) ^^^ (1 <<< n)) = i.val + 1
  · have hcond' : ((j.val + 1) ^^^ (2 ^ n)) = i.val + 1 := by rwa [← hsh]
    rw [ite_eq_left hcond, ite_eq_left hcond']
    have hfin : (⟨1 <<< n, one_shiftLeft_lt_two_pow (Nat.lt_succ_self n)⟩ : CubeIdx (n + 1)) =
        ⟨2 ^ n, two_pow_lt_two_pow_succ n⟩ := Fin.ext hsh
    refine (congrArg (fun x => slTwistCochain (n + 1) _ x) hfin).trans ?_
    dsimp only [slTwistCochain]
    have hb1 : ((2 ^ n) >>> 1) &&& 1 = 0 := by
      have hsr : (2 ^ n) >>> 1 = 2 ^ (n - 1) := by
        rw [← Nat.zero_add (2 ^ n), shiftRight_add_two_pow_of_lt (by omega : 1 < n) 0,
            (by decide : (0 >>> 1) = 0), Nat.zero_add]
      rw [hsr]; exact two_pow_and_one_zero (by omega : 1 ≤ n - 1)
    rw [hb1, two_pow_and_one_zero (by omega : 1 ≤ n)]; simp only [Nat.and_zero, Nat.zero_and, Nat.zero_xor]; rfl
  · have hcond' : ((j.val + 1) ^^^ (2 ^ n)) ≠ i.val + 1 := by rwa [← hsh]
    rw [ite_eq_right hcond, ite_eq_right hcond']


-- === [RANKJUMP-BLOCK 24B-1 START: Поглощение экватора оператором L_n] ===

private theorem two_pow_xor_sub_one_eq {n : Nat} (hn : 1 ≤ n) :
    (2 ^ n) ^^^ (2 ^ n - 1) = 2 ^ (n + 1) - 1 := by
  have hp : 2 ≤ 2 ^ n := Nat.pow_le_pow_right (by decide : 1 ≤ 2) hn
  have hlt : 2 ^ n - 1 < 2 ^ n := by omega
  have h1 := xor_two_pow_of_lt hlt
  rw [Nat.pow_succ, Nat.mul_two]; omega

private theorem nat_xor_cancel_left (a b : Nat) : a ^^^ (a ^^^ b) = b := by
  rw [← Nat.xor_assoc, Nat.xor_self, Nat.zero_xor]

theorem sl_compressedL_top_eq_zero {n : Nat} (hn : 4 ≤ n) (p q : WorkIdx (n + 1))
    (hpq : p = eqLowIdx n (by omega) ∨ p = eqHighIdx n (by omega) ∨
           q = eqLowIdx n (by omega) ∨ q = eqHighIdx n (by omega)) :
    let top : Fin (n + 1) := ⟨n, Nat.lt_succ_self n⟩
    compressedL (slTwistCochain (n + 1)) top p q = 0 := by
  intro top; rw [sl_compressedL_top_apply (by omega : 1 ≤ n)]
  apply ite_eq_right; intro hxor
  have hp16 : 16 ≤ 2 ^ n := sixteen_le_two_pow hn
  have hp_lt : p.val < 2 ^ (n + 1) - 2 := p.isLt
  have hq_lt : q.val < 2 ^ (n + 1) - 2 := q.isLt
  have h2n : 2 ^ (n + 1) = 2 ^ n + 2 ^ n := by rw [Nat.pow_succ, Nat.mul_two]
  have hsub1 : 2 ^ n - 2 + 1 = 2 ^ n - 1 := by omega
  have hsub2 : 2 ^ n - 1 + 1 = 2 ^ n := by omega
  rcases hpq with rfl | rfl | rfl | rfl
  · dsimp only [eqLowIdx] at hxor; rw [hsub1] at hxor
    have hq1 := (nat_xor_cancel_left (2 ^ n) (q.val + 1)).symm.trans (congrArg (2 ^ n ^^^ ·) hxor)
    rw [two_pow_xor_sub_one_eq (by omega), h2n] at hq1; omega
  · dsimp only [eqHighIdx] at hxor; rw [hsub2] at hxor
    have hq1 := (nat_xor_cancel_left (2 ^ n) (q.val + 1)).symm.trans (congrArg (2 ^ n ^^^ ·) hxor)
    rw [Nat.xor_self] at hq1; omega
  · dsimp only [eqLowIdx] at hxor; rw [hsub1] at hxor
    rw [two_pow_xor_sub_one_eq (by omega), h2n] at hxor; omega
  · dsimp only [eqHighIdx] at hxor; rw [hsub2] at hxor
    rw [Nat.xor_self] at hxor; omega

-- === [RANKJUMP-BLOCK 24B-2 START: Перестановка полукубов оператором L_n] ===

theorem sl_compressedL_top_lower_upper {n : Nat} (hn : 4 ≤ n) (u v : WorkIdx n) :
    let top : Fin (n + 1) := ⟨n, Nat.lt_succ_self n⟩
    compressedL (slTwistCochain (n + 1)) top (embedLower u) (embedUpper v) =
      if u = v then 1 else 0 := by
  intro top; rw [sl_compressedL_top_apply (by omega : 1 ≤ n)]
  have hv : v.val + 1 < 2 ^ n := by have := v.isLt; dsimp only [workDim] at this; omega
  have hadd : v.val + 2 ^ n + 1 = (v.val + 1) + 2 ^ n := by omega
  by_cases huv : u = v
  · rw [ite_eq_left huv]; apply ite_eq_left; dsimp only [embedLower, embedUpper]
    rw [hadd, xor_two_pow_add_two_pow hv, huv]
  · rw [ite_eq_right huv]; apply ite_eq_right; dsimp only [embedLower, embedUpper]; intro hxor
    rw [hadd, xor_two_pow_add_two_pow hv] at hxor
    exact huv (Fin.ext (by omega))

theorem sl_compressedL_top_upper_lower {n : Nat} (hn : 4 ≤ n) (u v : WorkIdx n) :
    let top : Fin (n + 1) := ⟨n, Nat.lt_succ_self n⟩
    compressedL (slTwistCochain (n + 1)) top (embedUpper u) (embedLower v) =
      if u = v then 1 else 0 := by
  intro top; rw [sl_compressedL_top_apply (by omega : 1 ≤ n)]
  have hv : v.val + 1 < 2 ^ n := by have := v.isLt; dsimp only [workDim] at this; omega
  by_cases huv : u = v
  · rw [ite_eq_left huv]; apply ite_eq_left; dsimp only [embedLower, embedUpper]
    rw [xor_two_pow_of_lt hv, huv]; omega
  · rw [ite_eq_right huv]; apply ite_eq_right; dsimp only [embedLower, embedUpper]; intro hxor
    rw [xor_two_pow_of_lt hv] at hxor
    exact huv (Fin.ext (by omega))

-- === [RANKJUMP-BLOCK 24B-3 START: Обнуление L_n внутри полукубов и столбец embedLower u] ===

theorem sl_compressedL_top_same_half_zero {n : Nat} (hn : 4 ≤ n) (u v : WorkIdx n) :
    let top : Fin (n + 1) := ⟨n, Nat.lt_succ_self n⟩
    compressedL (slTwistCochain (n + 1)) top (embedLower u) (embedLower v) = 0 ∧
    compressedL (slTwistCochain (n + 1)) top (embedUpper u) (embedUpper v) = 0 := by
  intro top; have hp16 : 16 ≤ 2 ^ n := sixteen_le_two_pow hn
  have hu : u.val + 1 < 2 ^ n := by have := u.isLt; dsimp only [workDim] at this; omega
  have hv : v.val + 1 < 2 ^ n := by have := v.isLt; dsimp only [workDim] at this; omega
  refine ⟨?_, ?_⟩
  · rw [sl_compressedL_top_apply (by omega : 1 ≤ n)]; apply ite_eq_right; intro hxor
    dsimp only [embedLower] at hxor; rw [xor_two_pow_of_lt hv] at hxor; omega
  · rw [sl_compressedL_top_apply (by omega : 1 ≤ n)]; apply ite_eq_right; intro hxor
    dsimp only [embedUpper] at hxor; have hadd : v.val + 2 ^ n + 1 = (v.val + 1) + 2 ^ n := by omega
    rw [hadd, xor_two_pow_add_two_pow hv] at hxor; omega

theorem sl_compressedL_top_col_lower {n : Nat} (hn : 4 ≤ n) (p : WorkIdx (n + 1)) (u : WorkIdx n) :
    let top : Fin (n + 1) := ⟨n, Nat.lt_succ_self n⟩
    compressedL (slTwistCochain (n + 1)) top p (embedLower u) =
      if p = embedUpper u then 1 else 0 := by
  intro top; have hp16 : 16 ≤ 2 ^ n := sixteen_le_two_pow hn
  rcases workIdx_succ_cases n (by omega : 2 ≤ n) p with ⟨w, rfl⟩ | ⟨w, rfl⟩ | hlo | hhi
  · rw [(sl_compressedL_top_same_half_zero hn w u).1, ite_eq_right (embedLower_ne_embedUpper w u)]
  · rw [sl_compressedL_top_upper_lower hn w u]
    by_cases hwu : w = u
    · rw [ite_eq_left hwu, ite_eq_left (congrArg embedUpper hwu)]
    · rw [ite_eq_right hwu, ite_eq_right (fun h => hwu (embedUpper_inj h))]
  · rw [hlo, sl_compressedL_top_eq_zero hn _ _ (Or.inl rfl), ite_eq_right]
    intro h; have hv := congrArg Fin.val h; dsimp only [eqLowIdx, embedUpper] at hv; omega
  · rw [hhi, sl_compressedL_top_eq_zero hn _ _ (Or.inr (Or.inl rfl)), ite_eq_right]
    intro h; have hv := congrArg Fin.val h; dsimp only [eqHighIdx, embedUpper] at hv; omega

-- === [RANKJUMP-BLOCK 24B-4 START: Строка embedLower u оператора L_n и индикаторное произведение] ===

theorem sl_compressedL_top_row_lower {n : Nat} (hn : 4 ≤ n) (u : WorkIdx n) (q : WorkIdx (n + 1)) :
    let top : Fin (n + 1) := ⟨n, Nat.lt_succ_self n⟩
    compressedL (slTwistCochain (n + 1)) top (embedLower u) q =
      if q = embedUpper u then 1 else 0 := by
  intro top; have hp16 : 16 ≤ 2 ^ n := sixteen_le_two_pow hn
  rcases workIdx_succ_cases n (by omega : 2 ≤ n) q with ⟨w, rfl⟩ | ⟨w, rfl⟩ | hlo | hhi
  · rw [(sl_compressedL_top_same_half_zero hn u w).1, ite_eq_right (embedLower_ne_embedUpper w u)]
  · rw [sl_compressedL_top_lower_upper hn u w]
    by_cases huw : u = w
    · rw [ite_eq_left huw, ite_eq_left (congrArg embedUpper huw.symm)]
    · rw [ite_eq_right huw, ite_eq_right (fun h => huw (embedUpper_inj h).symm)]
  · rw [hlo, sl_compressedL_top_eq_zero hn _ _ (Or.inr (Or.inr (Or.inl rfl))), ite_eq_right]
    intro h; have hv := congrArg Fin.val h; dsimp only [eqLowIdx, embedUpper] at hv; omega
  · rw [hhi, sl_compressedL_top_eq_zero hn _ _ (Or.inr (Or.inr (Or.inr rfl))), ite_eq_right]
    intro h; have hv := congrArg Fin.val h; dsimp only [eqHighIdx, embedUpper] at hv; omega

theorem ite_one_zero_mul (P Q : Prop) [Decidable P] [Decidable Q] :
    (if P then (1 : Int) else 0) * (if Q then 1 else 0) = if P ∧ Q then 1 else 0 := by
  by_cases hP : P
  · by_cases hQ : Q
    · rw [ite_eq_left hP, ite_eq_left hQ, ite_eq_left ⟨hP, hQ⟩]; rfl
    · rw [ite_eq_left hP, ite_eq_right hQ, ite_eq_right (c := P ∧ Q) (fun h => hQ h.2)]; rfl
  · rw [ite_eq_right hP, Int.zero_mul, ite_eq_right (c := P ∧ Q) (fun h => hP h.1)]

-- === [RANKJUMP-BLOCK 24B-5A START: Нормализация индикаторов ite независимо от Decidable] ===

private theorem ite_inst_true {P : Prop} [inst : Decidable P] (h : P) :
    @ite Int P inst 1 0 = 1 := by
  cases inst with
  | isTrue _ => rfl
  | isFalse hn => exact absurd h hn

private theorem ite_inst_false {P : Prop} [inst : Decidable P] (h : ¬P) :
    @ite Int P inst 1 0 = 0 := by
  cases inst with
  | isTrue hp => exact absurd hp h
  | isFalse _ => rfl

private theorem ite_nested_one_zero (P Q : Prop) [Decidable P] [Decidable Q] :
    (if Q then (if P then (1 : Int) else 0) else 0) = if Q ∧ P then 1 else 0 := by
  by_cases hQ : Q
  · by_cases hP : P
    · rw [ite_inst_true hP, ite_inst_true hQ, ite_inst_true ⟨hQ, hP⟩]
    · rw [ite_inst_false hP, ite_eq_left' hQ, ite_inst_false (fun h : Q ∧ P => hP h.2)]
  · rw [ite_eq_right' hQ, ite_inst_false (fun h : Q ∧ P => hQ h.1)]

private theorem ite_swap_and (P Q : Prop) [Decidable (P ∧ Q)] [Decidable (Q ∧ P)] :
    (if P ∧ Q then (1 : Int) else 0) = if Q ∧ P then 1 else 0 := by
  by_cases h : P ∧ Q
  · rw [ite_inst_true h, ite_inst_true (And.intro h.2 h.1)]
  · rw [ite_inst_false h, ite_inst_false (fun h' : Q ∧ P => h (And.intro h'.2 h'.1))]

-- === [RANKJUMP-BLOCK 24B-5B START: Коммутатор L_n с вращением в нижнем полукубе] ===

private theorem comm_four_indicators (a b c d : Int) :
    (a - b) - (c - d) = (a + d) - (b + c) := by
  omega

theorem sl_compressedL_top_comm_elemSkew_lower {n : Nat} (hn : 4 ≤ n) (u v : WorkIdx n) :
    let top : Fin (n + 1) := ⟨n, Nat.lt_succ_self n⟩
    matComm (compressedL (slTwistCochain (n + 1)) top) (elemSkew (embedLower u) (embedLower v)) =
      matSub (elemSym (embedUpper u) (embedLower v)) (elemSym (embedUpper v) (embedLower u)) := by
  intro top; funext p q
  dsimp only [matComm, matSub, elemSkew, elemSym, matAdd]
  rw [matMul_sub_right (compressedL (slTwistCochain (n + 1)) top) (elemE (embedLower u) (embedLower v)) (elemE (embedLower v) (embedLower u)),
      matMul_sub_left (elemE (embedLower u) (embedLower v)) (elemE (embedLower v) (embedLower u)) (compressedL (slTwistCochain (n + 1)) top)]
  dsimp only [matSub]
  rw [matMul_elemE_right (compressedL (slTwistCochain (n + 1)) top) (embedLower u) (embedLower v),
      matMul_elemE_right (compressedL (slTwistCochain (n + 1)) top) (embedLower v) (embedLower u),
      matMul_elemE_left (embedLower u) (embedLower v) (compressedL (slTwistCochain (n + 1)) top),
      matMul_elemE_left (embedLower v) (embedLower u) (compressedL (slTwistCochain (n + 1)) top)]
  rw [sl_compressedL_top_col_lower hn p u, sl_compressedL_top_col_lower hn p v,
      sl_compressedL_top_row_lower hn v q, sl_compressedL_top_row_lower hn u q]
  dsimp only [elemE]
  rw [ite_nested_one_zero, ite_nested_one_zero, ite_nested_one_zero, ite_nested_one_zero,
      ite_swap_and (q = embedLower v) (p = embedUpper u),
      ite_swap_and (q = embedLower u) (p = embedUpper v),
      comm_four_indicators]
  try (congr 1 <;> congr 1 <;> exact congrArg (fun d => @ite Int _ d 1 0) (Subsingleton.elim _ _))

-- === [RANKJUMP-BLOCK 24C-1 START: Выделение межслойного elemSym из коммутатора L_n] ===

private theorem matComm_sub_left_24c {m : Nat} (A B C : Mat m) :
    matComm (matSub A B) C = matSub (matComm A C) (matComm B C) := by
  dsimp only [matComm]; rw [matMul_sub_left, matMul_sub_right]
  funext i j; dsimp only [matSub]; omega

private theorem matComm_elemSym_disjoint_zero {m : Nat} (a b c d : Fin m)
    (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d) :
    matComm (elemSym a b) (elemSkew c d) = fun _ _ => (0 : Int) := by
  dsimp only [matComm, elemSym, elemSkew]
  rw [matMul_add_left (elemE a b) (elemE b a), matMul_sub_right (elemE a b),
      matMul_sub_right (elemE b a), matMul_sub_left (elemE c d) (elemE d c),
      matMul_add_right (elemE c d), matMul_add_right (elemE d c),
      matMul_elemE_ne a b c d hbc, matMul_elemE_ne a b d c hbd,
      matMul_elemE_ne b a c d hac, matMul_elemE_ne b a d c had,
      matMul_elemE_ne c d a b had.symm, matMul_elemE_ne c d b a hbd.symm,
      matMul_elemE_ne d c a b hac.symm, matMul_elemE_ne d c b a hbc.symm]
  funext i j; dsimp only [matAdd, matSub]; omega

theorem extract_interlayer_sym_of_skew {n : Nat} (hn : 4 ≤ n) (u v w : WorkIdx n)
    (huv : u ≠ v) (huw : u ≠ w) (hvw : v ≠ w)
    (hlow_uv : DyadicSkewReach (CompressedGen (slTwistCochain (n + 1))) (embedLower u) (embedLower v))
    (hup_uw : DyadicSkewReach (CompressedGen (slTwistCochain (n + 1))) (embedUpper u) (embedUpper w)) :
    DyadicLieSpan (CompressedGen (slTwistCochain (n + 1))) (elemSym (embedUpper w) (embedLower v)) := by
  let top : Fin (n + 1) := ⟨n, Nat.lt_succ_self n⟩
  have hc1 := DyadicLieSpan.comm (DyadicLieSpan.of_gen (CompressedGen.left top)) hlow_uv
  rw [sl_compressedL_top_comm_elemSkew_lower hn u v] at hc1
  have hc2 := DyadicLieSpan.comm hc1 hup_uw
  rw [matComm_sub_left_24c, elemSym_symm (embedUpper u) (embedLower v),
      comm_elemSym_elemSkew (embedLower v) (embedUpper u) (embedUpper w)
        (embedLower_ne_embedUpper v u) (embedLower_ne_embedUpper v w) (fun h => huw (embedUpper_inj h)),
      matComm_elemSym_disjoint_zero (embedUpper v) (embedLower u) (embedUpper u) (embedUpper w)
        (fun h => huv.symm (embedUpper_inj h)) (fun h => hvw (embedUpper_inj h))
        (embedLower_ne_embedUpper u u) (embedLower_ne_embedUpper u w),
      elemSym_symm (embedLower v) (embedUpper w)] at hc2
  have hsub0 : matSub (elemSym (embedUpper w) (embedLower v)) (fun _ _ => (0 : Int)) =
      elemSym (embedUpper w) (embedLower v) := by
    funext i j; dsimp only [matSub]; omega
  rwa [hsub0] at hc2

-- === [RANKJUMP-BLOCK 24C-2 START: Коммутатор двух elemSym и симметрический базис нижнего слоя] ===

private theorem comm_elemSym_chain {m : Nat} (a b c : Fin m)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    matComm (elemSym a b) (elemSym b c) = elemSkew a c := by
  dsimp only [matComm, elemSym, elemSkew]
  rw [matMul_add_left (elemE a b) (elemE b a), matMul_add_right (elemE a b),
      matMul_add_right (elemE b a), matMul_add_left (elemE b c) (elemE c b),
      matMul_add_right (elemE b c), matMul_add_right (elemE c b),
      matMul_elemE_eq a b c, matMul_elemE_ne a b c b hbc,
      matMul_elemE_ne b a b c hab, matMul_elemE_ne b a c b hac,
      matMul_elemE_ne b c a b hac.symm, matMul_elemE_ne b c b a hbc.symm,
      matMul_elemE_ne c b a b hab.symm, matMul_elemE_eq c b a]
  funext i j; dsimp only [matAdd, matSub]; omega

private theorem matComm_elemDiag_elemSkew_24c {m : Nat} (u v : Fin m) (huv : u ≠ v) :
    matComm (elemDiag u v) (elemSkew u v) = matSmul 2 (elemSym u v) := by
  dsimp only [matComm, elemDiag, elemSkew]
  rw [matMul_sub_left (elemE u u) (elemE v v) (matSub (elemE u v) (elemE v u)),
      matMul_sub_right (elemE u u) (elemE u v) (elemE v u),
      matMul_sub_right (elemE v v) (elemE u v) (elemE v u),
      matMul_sub_left (elemE u v) (elemE v u) (matSub (elemE u u) (elemE v v)),
      matMul_sub_right (elemE u v) (elemE u u) (elemE v v),
      matMul_sub_right (elemE v u) (elemE u u) (elemE v v),
      matMul_elemE_eq u u v, matMul_elemE_ne u u v u huv,
      matMul_elemE_ne v v u v huv.symm, matMul_elemE_eq v v u,
      matMul_elemE_ne u v u u huv.symm, matMul_elemE_eq u v v,
      matMul_elemE_eq v u u, matMul_elemE_ne v u v v huv]
  funext i j; dsimp only [matAdd, matSub, matSmul, elemSym]; omega

theorem lower_elemSym_53_of_hlow (n : Nat) (hn : 4 ≤ n)
    (hlow : ∀ u v : WorkIdx n, DyadicSkewReach (CompressedGen (slTwistCochain (n + 1))) (embedLower u) (embedLower v)) :
    let u5 : WorkIdx n := ⟨5, by have := sixteen_le_two_pow hn; dsimp only [workDim]; omega⟩
    let v3 : WorkIdx n := ⟨3, by have := sixteen_le_two_pow hn; dsimp only [workDim]; omega⟩
    DyadicLieSpan (CompressedGen (slTwistCochain (n + 1))) (elemSym (embedLower u5) (embedLower v3)) := by
  intro u5 v3
  have hn1 : 4 ≤ n + 1 := by omega
  have hu5_eq : defectU5 (n + 1) hn1 = embedLower u5 := Fin.ext rfl
  have hv3_eq : defectV3 (n + 1) hn1 = embedLower v3 := Fin.ext rfl
  have hne : embedLower u5 ≠ embedLower v3 := by
    intro h; have := congrArg Fin.val h; dsimp only [embedLower, u5, v3] at this; omega
  have hc1 := DyadicLieSpan.comm (sym53DefectMat_in_span (n + 1) hn1) (hlow u5 v3)
  rw [← hu5_eq, ← hv3_eq,
      isolated_defect_comm_eq_diag (sym53DefectMat (n + 1) hn1) (defectU5 (n + 1) hn1)
        (defectV3 (n + 1) hn1) (defectU5_ne_defectV3 (n + 1) hn1) 1
        (sym53DefectMat_iso (n + 1) hn1), hu5_eq, hv3_eq] at hc1
  have hpos : matSmul (-1) (matSmul (-2 * 1) (elemDiag (embedLower u5) (embedLower v3))) =
      matSmul 2 (elemDiag (embedLower u5) (embedLower v3)) := by
    funext i j; dsimp only [matSmul]; omega
  have hH := DyadicLieSpan.smul (-1) hc1
  rw [hpos] at hH
  have hsym2 := DyadicLieSpan.comm (DyadicLieSpan.div2 hH) (hlow u5 v3)
  rw [matComm_elemDiag_elemSkew_24c (embedLower u5) (embedLower v3) hne] at hsym2
  exact DyadicLieSpan.div2 hsym2

-- === [RANKJUMP-BLOCK 24C-3 START: Финальный межслойный мост hbridge из hlow и hup] ===

theorem build_interlayer_bridge_succ (n : Nat) (hn : 4 ≤ n)
    (hlow : ∀ u v : WorkIdx n, DyadicSkewReach (CompressedGen (slTwistCochain (n + 1))) (embedLower u) (embedLower v))
    (hup : ∀ u v : WorkIdx n, DyadicSkewReach (CompressedGen (slTwistCochain (n + 1))) (embedUpper u) (embedUpper v)) :
    let z₀ : WorkIdx n := ⟨0, by have := sixteen_le_two_pow hn; dsimp only [workDim]; omega⟩
    DyadicSkewReach (CompressedGen (slTwistCochain (n + 1))) (embedLower z₀) (embedUpper z₀) := by
  intro z₀
  have hm : 14 ≤ workDim n := by have := sixteen_le_two_pow hn; dsimp only [workDim]; omega
  let u5 : WorkIdx n := ⟨5, by omega⟩
  let v3 : WorkIdx n := ⟨3, by omega⟩
  have h53 : DyadicLieSpan (CompressedGen (slTwistCochain (n + 1))) (elemSym (embedLower u5) (embedLower v3)) :=
    lower_elemSym_53_of_hlow n hn hlow
  have h03 := DyadicLieSpan.comm h53 (hlow u5 z₀)
  rw [elemSym_symm (embedLower u5) (embedLower v3),
      comm_elemSym_elemSkew (embedLower v3) (embedLower u5) (embedLower z₀)
        (fun h => by have := congrArg Fin.val (embedLower_inj h); dsimp only [v3, u5] at this; omega)
        (fun h => by have := congrArg Fin.val (embedLower_inj h); dsimp only [v3, z₀] at this; omega)
        (fun h => by have := congrArg Fin.val (embedLower_inj h); dsimp only [u5, z₀] at this; omega)] at h03
  have hinter := extract_interlayer_sym_of_skew hn u5 v3 z₀
    (fun h => by have := congrArg Fin.val h; dsimp only [u5, v3] at this; omega)
    (fun h => by have := congrArg Fin.val h; dsimp only [u5, z₀] at this; omega)
    (fun h => by have := congrArg Fin.val h; dsimp only [v3, z₀] at this; omega)
    (hlow u5 v3) (hup u5 z₀)
  have hbr := DyadicLieSpan.comm h03 hinter
  rw [elemSym_symm (embedLower v3) (embedLower z₀),
      elemSym_symm (embedUpper z₀) (embedLower v3),
      comm_elemSym_chain (embedLower z₀) (embedLower v3) (embedUpper z₀)
        (fun h => by have := congrArg Fin.val (embedLower_inj h); dsimp only [z₀, v3] at this; omega)
        (embedLower_ne_embedUpper z₀ z₀)
        (embedLower_ne_embedUpper v3 z₀)] at hbr
  exact hbr

-- === [RANKJUMP-BLOCK 25-1 START: Побитовые формулы экватора по оси 0] ===

private theorem sub_two_add_one_div_pow2 {n m : Nat} (hn : 4 ≤ n) :
    (2 ^ n - 2 + 1) / 2 ^ (m + 1) = (2 ^ n - 2) / 2 ^ (m + 1) := by
  have hp : 16 ≤ 2 ^ n := sixteen_le_two_pow hn
  by_cases hmn : m + 1 ≤ n
  · obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hmn
    have hpow : 2 ^ n = 2 ^ (m + 1) * 2 ^ d := by rw [hd, Nat.pow_add]
    have h2m : 2 ≤ 2 ^ (m + 1) := Nat.pow_le_pow_right (by decide : 1 ≤ 2) (by omega : 1 ≤ m + 1)
    have h1d : 1 ≤ 2 ^ d := Nat.one_le_two_pow
    have hle : 2 ^ (m + 1) ≤ 2 ^ (m + 1) * 2 ^ d := Nat.le_mul_of_pos_right _ (by omega)
    have hmul_sub : 2 ^ (m + 1) * 2 ^ d = 2 ^ (m + 1) * (2 ^ d - 1) + 2 ^ (m + 1) := by
      rw [Nat.mul_sub_left_distrib, Nat.mul_one]; omega
    have hdec1 : 2 ^ n - 2 + 1 = 2 ^ (m + 1) * (2 ^ d - 1) + (2 ^ (m + 1) - 1) := by
      rw [hpow, hmul_sub]; omega
    have hdec2 : 2 ^ n - 2 = 2 ^ (m + 1) * (2 ^ d - 1) + (2 ^ (m + 1) - 2) := by
      rw [hpow, hmul_sub]; omega
    rw [hdec1, hdec2, Nat.mul_add_div (by omega : 0 < 2 ^ (m + 1)),
        Nat.mul_add_div (by omega : 0 < 2 ^ (m + 1)),
        Nat.div_eq_of_lt (by omega : 2 ^ (m + 1) - 1 < 2 ^ (m + 1)),
        Nat.div_eq_of_lt (by omega : 2 ^ (m + 1) - 2 < 2 ^ (m + 1))]
  · have hlt : 2 ^ n < 2 ^ (m + 1) := Nat.pow_lt_pow_right (by decide : 1 < 2) (by omega)
    rw [Nat.div_eq_of_lt (by omega), Nat.div_eq_of_lt (by omega)]

private theorem sub_one_xor_one_eq_sub_two {n : Nat} (hn : 4 ≤ n) :
    (2 ^ n - 1) ^^^ 1 = 2 ^ n - 2 := by
  have hp : 16 ≤ 2 ^ n := sixteen_le_two_pow hn
  have hmul2 : 2 ^ n = 2 * 2 ^ (n - 1) := by
    rw [← (by decide : 2 ^ 1 = 2), Nat.mul_comm, ← Nat.pow_add, Nat.sub_add_cancel (by omega : 1 ≤ n)]
  have h1 : (2 ^ n - 2) + 1 = (2 ^ n - 2) ^^^ 1 := by
    apply Nat.eq_of_testBit_eq; intro k; rw [Nat.testBit_xor]
    cases k with
    | zero =>
      rw [Nat.testBit_zero, Nat.testBit_zero]
      have hev : decide ((2 ^ n - 2) % 2 = 1) = false := decide_eq_false (by omega)
      have hodd : decide ((2 ^ n - 2 + 1) % 2 = 1) = true := decide_eq_true (by omega)
      rw [hev, hodd]; decide
    | succ m =>
      have h2 : 2 ≤ 2 ^ (m + 1) := Nat.pow_le_pow_right (by decide : 1 ≤ 2) (by omega : 1 ≤ m + 1)
      rw [Nat.testBit_eq_decide_div_mod_eq, Nat.testBit_eq_decide_div_mod_eq,
          Nat.testBit_eq_decide_div_mod_eq, Nat.div_eq_of_lt (by omega : 1 < 2 ^ (m + 1)),
          sub_two_add_one_div_pow2 hn, Nat.zero_mod, (by decide : decide (0 = 1) = false), Bool.xor_false]
  have h2 : ((2 ^ n - 2) ^^^ 1) ^^^ 1 = (2 ^ n - 1) ^^^ 1 :=
    congrArg (· ^^^ 1) (by rw [← h1]; omega)
  rw [Nat.xor_assoc, Nat.xor_self, Nat.xor_zero] at h2
  exact h2.symm

private theorem sub_one_and_seven {n : Nat} (hn : 4 ≤ n) :
    (2 ^ n - 1) &&& 7 = 7 := by
  have hp : 16 ≤ 2 ^ n := sixteen_le_two_pow hn
  have h8 : 2 ^ n = 8 * 2 ^ (n - 3) := by
    rw [← (by decide : 2 ^ 3 = 8), Nat.mul_comm, ← Nat.pow_add, Nat.sub_add_cancel (by omega : 3 ≤ n)]
  apply Nat.eq_of_testBit_eq; intro k; rw [Nat.testBit_and]
  rcases (by omega : k = 0 ∨ k = 1 ∨ k = 2 ∨ 3 ≤ k) with rfl | rfl | rfl | hk3
  · rw [Nat.testBit_zero, Nat.testBit_zero]; simp only [decide_eq_true (by omega : (2 ^ n - 1) % 2 = 1)]; decide
  · rw [Nat.testBit_eq_decide_div_mod_eq]; simp only [decide_eq_true (by omega : ((2 ^ n - 1) / 2 ^ 1) % 2 = 1)]; decide
  · rw [Nat.testBit_eq_decide_div_mod_eq]; simp only [decide_eq_true (by omega : ((2 ^ n - 1) / 2 ^ 2) % 2 = 1)]; decide
  · have hlt : 7 < 2 ^ k := Nat.lt_of_lt_of_le (by decide : 7 < 2 ^ 3)
      (Nat.pow_le_pow_right (by decide : 1 ≤ 2) hk3)
    have h7 : (7 : Nat).testBit k = false := by
      rw [Nat.testBit_eq_decide_div_mod_eq, Nat.div_eq_of_lt hlt]; rfl
    rw [h7, Bool.and_false]

private theorem slTwistCochain_one_sub_one {n : Nat} (hn : 4 ≤ n) :
    slTwistCochain (n + 1) ⟨1, by have := sixteen_le_two_pow hn; rw [Nat.pow_succ]; omega⟩
      ⟨2 ^ n - 1, by have := sixteen_le_two_pow hn; rw [Nat.pow_succ]; omega⟩ = 1 := by
  rw [slTwistCochain_mod8]; dsimp only; rw [sub_one_and_seven hn]; decide

-- === [RANKJUMP-BLOCK 25-2A START: Побитовый хвост (2^n - 2) &&& 7 и знак T_{2,1}(1, 2^n - 2)] ===

private theorem sub_two_and_seven {n : Nat} (hn : 4 ≤ n) :
    (2 ^ n - 2) &&& 7 = 6 := by
  have h8 : 2 ^ n = 8 * 2 ^ (n - 3) := by
    rw [← (by decide : 2 ^ 3 = 8), Nat.mul_comm, ← Nat.pow_add, Nat.sub_add_cancel (by omega : 3 ≤ n)]
  have hp := sixteen_le_two_pow hn
  apply Nat.eq_of_testBit_eq; intro k; rw [Nat.testBit_and]
  rcases (by omega : k = 0 ∨ k = 1 ∨ k = 2 ∨ 3 ≤ k) with rfl | rfl | rfl | hk3
  · rw [Nat.testBit_zero, Nat.testBit_zero]
    have hf : decide ((2 ^ n - 2) % 2 = 1) = false := decide_eq_false (by omega)
    rw [hf]; decide
  · rw [Nat.testBit_eq_decide_div_mod_eq]
    have ht : decide (((2 ^ n - 2) / 2 ^ 1) % 2 = 1) = true := decide_eq_true (by omega)
    rw [ht]; decide
  · rw [Nat.testBit_eq_decide_div_mod_eq]
    have ht : decide (((2 ^ n - 2) / 2 ^ 2) % 2 = 1) = true := decide_eq_true (by omega)
    rw [ht]; decide
  · have hlt7 : 7 < 2 ^ k := Nat.lt_of_lt_of_le (by decide : 7 < 2 ^ 3)
      (Nat.pow_le_pow_right (by decide : 1 ≤ 2) hk3)
    have h7k : (7 : Nat).testBit k = false := by
      rw [Nat.testBit_eq_decide_div_mod_eq, Nat.div_eq_of_lt hlt7]; rfl
    have h6k : (6 : Nat).testBit k = false := by
      rw [Nat.testBit_eq_decide_div_mod_eq, Nat.div_eq_of_lt (by omega : 6 < 2 ^ k)]; rfl
    rw [h7k, h6k, Bool.and_false]

private theorem slTwistCochain_one_sub_two {n : Nat} (hn : 4 ≤ n) :
    slTwistCochain (n + 1) ⟨1, by have := sixteen_le_two_pow hn; rw [Nat.pow_succ]; omega⟩
      ⟨2 ^ n - 2, by have := sixteen_le_two_pow hn; rw [Nat.pow_succ]; omega⟩ = -1 := by
  rw [slTwistCochain_mod8]; dsimp only; rw [sub_two_and_seven hn]; decide

-- === [RANKJUMP-BLOCK 25-2B START: Матричные элементы L_0 на экваторе e_low] ===

private theorem slTwistCochain_one_sub_one_25 {n : Nat} (hn : 4 ≤ n) :
    slTwistCochain (n + 1) ⟨1, by have := sixteen_le_two_pow hn; rw [Nat.pow_succ]; omega⟩
      ⟨2 ^ n - 1, by have := sixteen_le_two_pow hn; rw [Nat.pow_succ]; omega⟩ = 1 := by
  rw [slTwistCochain_mod8]; dsimp only; rw [sub_one_and_seven hn]; decide

theorem eqLow_axis0_entries (n : Nat) (hn : 4 ≤ n) :
    let a0 : Fin (n + 1) := ⟨0, by omega⟩
    let elow : WorkIdx (n + 1) := eqLowIdx n (by omega)
    let ulow : WorkIdx (n + 1) := embedLower ⟨2 ^ n - 3, by have := sixteen_le_two_pow hn; dsimp only [workDim]; omega⟩
    (∀ q : WorkIdx (n + 1), compressedL (slTwistCochain (n + 1)) a0 elow q = if q = ulow then -1 else 0) ∧
    (∀ p : WorkIdx (n + 1), compressedL (slTwistCochain (n + 1)) a0 p elow = if p = ulow then 1 else 0) := by
  intro a0 elow ulow
  have hp := sixteen_le_two_pow hn
  have hsh : (1 <<< 0 : Nat) = 1 := rfl
  have hel_val : elow.val + 1 = 2 ^ n - 1 := by dsimp only [elow, eqLowIdx]; omega
  have hul_val : ulow.val + 1 = 2 ^ n - 2 := by dsimp only [ulow, embedLower]; omega
  have hxor1 : (2 ^ n - 1) ^^^ 1 = 2 ^ n - 2 := sub_one_xor_one_eq_sub_two hn
  have hxor2 : (2 ^ n - 2) ^^^ 1 = 2 ^ n - 1 := by
    have h0 := congrArg (· ^^^ 1) hxor1
    rw [Nat.xor_assoc, Nat.xor_self, Nat.xor_zero] at h0
    exact h0.symm
  refine ⟨fun q => ?_, fun p => ?_⟩
  · dsimp only [compressedL, a0, basisCubeIdx, workToCubeIdx]
    by_cases hq : q = ulow
    · have hcond : ((1 <<< 0) ^^^ (q.val + 1)) = elow.val + 1 := by
        rw [hq, hsh, hul_val, hel_val, Nat.xor_comm 1 (2 ^ n - 2)]; exact hxor2
      have hq_val : q.val + 1 = 2 ^ n - 2 := (congrArg (fun x : WorkIdx (n + 1) => x.val + 1) hq).trans hul_val
      rw [ite_eq_left hq, ite_eq_left hcond]
      exact (congrArg (fun x => slTwistCochain (n + 1) x _) (Fin.ext hsh)).trans
        ((congrArg (slTwistCochain (n + 1) ⟨1, by rw [Nat.pow_succ]; omega⟩)
          (Fin.ext hq_val)).trans (slTwistCochain_one_sub_two hn))
    · rw [ite_eq_right hq]; apply ite_eq_right; intro hc
      rw [hsh, hel_val] at hc
      have hq1 := (nat_xor_cancel_left 1 (q.val + 1)).symm.trans (congrArg (1 ^^^ ·) hc)
      rw [Nat.xor_comm 1 (2 ^ n - 1), hxor1] at hq1
      exact hq (Fin.ext (by omega))
  · dsimp only [compressedL, a0, basisCubeIdx, workToCubeIdx]
    by_cases hp' : p = ulow
    · have hcond : ((1 <<< 0) ^^^ (elow.val + 1)) = p.val + 1 := by
        rw [hp', hsh, hul_val, hel_val, Nat.xor_comm 1 (2 ^ n - 1)]; exact hxor1
      rw [ite_eq_left hp', ite_eq_left hcond]
      exact (congrArg (fun x => slTwistCochain (n + 1) x _) (Fin.ext hsh)).trans
        ((congrArg (slTwistCochain (n + 1) ⟨1, by rw [Nat.pow_succ]; omega⟩)
          (Fin.ext hel_val)).trans (slTwistCochain_one_sub_one_25 hn))
    · rw [ite_eq_right hp']; apply ite_eq_right; intro hc
      rw [hsh, hel_val, Nat.xor_comm 1 (2 ^ n - 1), hxor1] at hc
      exact hp' (Fin.ext (by omega))


-- === [RANKJUMP-BLOCK 25-3A START: Диагональный базис нижнего слоя из hlow] ===

private theorem lower_elemSym_53_target (n : Nat) (hn : 4 ≤ n)
    (hlow : ∀ u v : WorkIdx n, DyadicSkewReach (CompressedGen (slTwistCochain (n + 1))) (embedLower u) (embedLower v))
    (w : WorkIdx n) (hw5 : w.val ≠ 5) :
    DyadicLieSpan (CompressedGen (slTwistCochain (n + 1)))
      (elemSym (embedLower ⟨5, by have := sixteen_le_two_pow hn; dsimp only [workDim]; omega⟩) (embedLower w)) := by
  let u5 : WorkIdx n := ⟨5, by have := sixteen_le_two_pow hn; dsimp only [workDim]; omega⟩
  let v3 : WorkIdx n := ⟨3, by have := sixteen_le_two_pow hn; dsimp only [workDim]; omega⟩
  have h53 : DyadicLieSpan (CompressedGen (slTwistCochain (n + 1))) (elemSym (embedLower u5) (embedLower v3)) :=
    lower_elemSym_53_of_hlow n hn hlow
  by_cases hw3 : w.val = 3
  · have hw_eq : w = v3 := Fin.ext hw3
    have hgoal : elemSym (embedLower u5) (embedLower w) = elemSym (embedLower u5) (embedLower v3) :=
      congrArg (fun x => elemSym (embedLower u5) (embedLower x)) hw_eq
    dsimp only [u5] at hgoal ⊢
    rwa [hgoal]
  · have hc := DyadicLieSpan.comm h53 (hlow v3 w)
    rw [comm_elemSym_elemSkew (embedLower u5) (embedLower v3) (embedLower w)
      (fun h => by have := congrArg Fin.val (embedLower_inj h); dsimp only [u5, v3] at this; omega)
      (fun h => hw5 (congrArg Fin.val (embedLower_inj h)).symm)
      (fun h => hw3 (congrArg Fin.val (embedLower_inj h)).symm)] at hc
    exact hc

theorem lower_elemDiag_of_hlow (n : Nat) (hn : 4 ≤ n)
    (hlow : ∀ u v : WorkIdx n, DyadicSkewReach (CompressedGen (slTwistCochain (n + 1))) (embedLower u) (embedLower v))
    (a b : WorkIdx n) (hab : a ≠ b) :
    DyadicLieSpan (CompressedGen (slTwistCochain (n + 1))) (elemDiag (embedLower a) (embedLower b)) := by
  let u5 : WorkIdx n := ⟨5, by have := sixteen_le_two_pow hn; dsimp only [workDim]; omega⟩
  have hsym : DyadicLieSpan (CompressedGen (slTwistCochain (n + 1))) (elemSym (embedLower a) (embedLower b)) := by
    by_cases ha5 : a.val = 5
    · have ha_eq : a = u5 := Fin.ext ha5
      have hb5 : b.val ≠ 5 := fun h => hab (ha_eq.trans (Fin.ext h).symm)
      have hgoal : elemSym (embedLower a) (embedLower b) = elemSym (embedLower u5) (embedLower b) :=
        congrArg (fun x => elemSym (embedLower x) (embedLower b)) ha_eq
      rw [hgoal]; exact lower_elemSym_53_target n hn hlow b hb5
    · have h5a : DyadicLieSpan (CompressedGen (slTwistCochain (n + 1))) (elemSym (embedLower a) (embedLower u5)) := by
        rw [elemSym_symm]; exact lower_elemSym_53_target n hn hlow a ha5
      by_cases hb5 : b.val = 5
      · have hb_eq : b = u5 := Fin.ext hb5
        have hgoal : elemSym (embedLower a) (embedLower b) = elemSym (embedLower a) (embedLower u5) :=
          congrArg (fun x => elemSym (embedLower a) (embedLower x)) hb_eq
        rw [hgoal]; exact h5a
      · have hc := DyadicLieSpan.comm h5a (hlow u5 b)
        rw [comm_elemSym_elemSkew (embedLower a) (embedLower u5) (embedLower b)
          (fun h => ha5 (congrArg Fin.val (embedLower_inj h)))
          (fun h => hab (embedLower_inj h))
          (fun h => hb5 (congrArg Fin.val (embedLower_inj h)).symm)] at hc
        exact hc
  have hc := DyadicLieSpan.comm hsym (hlow a b)
  rw [comm_elemSym_elemSkew_diag (embedLower a) (embedLower b) (fun h => hab (embedLower_inj h))] at hc
  have hpos : matSmul (-1) (matSmul (-2) (elemDiag (embedLower a) (embedLower b))) =
      matSmul 2 (elemDiag (embedLower a) (embedLower b)) := by
    funext i j; dsimp only [matSmul]; omega
  have hc2 := DyadicLieSpan.smul (-1) hc
  rw [hpos] at hc2; exact DyadicLieSpan.div2 hc2

-- === [RANKJUMP-BLOCK 25-3B-1 START: Нулевая строка и столбец w = embedLower 0 в L_0^{(n+1)}] ===

private theorem compressedL_axis0_w0_zero (n : Nat) (hn : 4 ≤ n) :
    let a0 : Fin (n + 1) := ⟨0, by omega⟩
    let w : WorkIdx (n + 1) := embedLower ⟨0, by have := sixteen_le_two_pow hn; dsimp only [workDim]; omega⟩
    (∀ j : WorkIdx (n + 1), compressedL (slTwistCochain (n + 1)) a0 w j = 0) ∧
    (∀ i : WorkIdx (n + 1), compressedL (slTwistCochain (n + 1)) a0 i w = 0) := by
  intro a0 w
  have hw_val : w.val = 0 := rfl
  refine ⟨fun j => ?_, fun i => ?_⟩
  · dsimp only [compressedL, a0, basisCubeIdx, workToCubeIdx]
    apply ite_eq_right; intro hc
    rw [hw_val] at hc
    have h1 := (nat_xor_cancel_left (1 <<< 0) (j.val + 1)).symm.trans (congrArg ((1 <<< 0) ^^^ ·) hc)
    have h0 : (1 <<< 0) ^^^ (0 + 1) = 0 := by decide
    rw [h0] at h1; omega
  · dsimp only [compressedL, a0, basisCubeIdx, workToCubeIdx]
    apply ite_eq_right; intro hc
    rw [hw_val] at hc
    have h0 : (1 <<< 0) ^^^ (0 + 1) = 0 := by decide
    rw [h0] at hc; omega

-- === [RANKJUMP-BLOCK 25-3B-2A START: Строка и столбец ulow в L_0^{(n+1)} вне экватора elow] ===

private theorem compressedL_axis0_ulow_off_eq (n : Nat) (hn : 4 ≤ n) :
    let a0 : Fin (n + 1) := ⟨0, by omega⟩
    let elow : WorkIdx (n + 1) := eqLowIdx n (by omega)
    let ulow : WorkIdx (n + 1) := embedLower ⟨2 ^ n - 3, by have := sixteen_le_two_pow hn; dsimp only [workDim]; omega⟩
    (∀ j : WorkIdx (n + 1), j ≠ elow → compressedL (slTwistCochain (n + 1)) a0 ulow j = 0) ∧
    (∀ i : WorkIdx (n + 1), i ≠ elow → compressedL (slTwistCochain (n + 1)) a0 i ulow = 0) := by
  intro a0 elow ulow
  have hel_val : elow.val + 1 = 2 ^ n - 1 := by
    have := sixteen_le_two_pow hn; dsimp only [elow, eqLowIdx]; omega
  have hul_val : ulow.val + 1 = 2 ^ n - 2 := by
    have := sixteen_le_two_pow hn; dsimp only [ulow, embedLower]; omega
  have hxor2 : (2 ^ n - 2) ^^^ 1 = 2 ^ n - 1 := by
    have h0 := congrArg (· ^^^ 1) (sub_one_xor_one_eq_sub_two hn)
    rw [Nat.xor_assoc, Nat.xor_self, Nat.xor_zero] at h0; exact h0.symm
  refine ⟨fun j hje => ?_, fun i hie => ?_⟩
  · dsimp only [compressedL, a0, basisCubeIdx, workToCubeIdx]; apply ite_eq_right; intro hc
    rw [hul_val] at hc
    have h1 := (nat_xor_cancel_left (1 <<< 0) (j.val + 1)).symm.trans (congrArg ((1 <<< 0) ^^^ ·) hc)
    rw [Nat.xor_comm (1 <<< 0) (2 ^ n - 2), (by decide : (1 <<< 0 : Nat) = 1), hxor2] at h1
    exact hje (Fin.ext (by omega))
  · dsimp only [compressedL, a0, basisCubeIdx, workToCubeIdx]; apply ite_eq_right; intro hc
    rw [hul_val] at hc
    rw [Nat.xor_comm (1 <<< 0) (2 ^ n - 2), (by decide : (1 <<< 0 : Nat) = 1), hxor2] at hc
    exact hie (Fin.ext (by omega))

-- === [RANKJUMP-BLOCK 25-3B-2B START: Выделение экваториального моста heq_low] ===

private theorem double_comm_elemDiag_eqLow_axis0 (n : Nat) (hn : 4 ≤ n) :
    let a0 : Fin (n + 1) := ⟨0, by omega⟩
    let elow : WorkIdx (n + 1) := eqLowIdx n (by omega)
    let ulow : WorkIdx (n + 1) := embedLower ⟨2 ^ n - 3, by have := sixteen_le_two_pow hn; dsimp only [workDim]; omega⟩
    let w : WorkIdx (n + 1) := embedLower ⟨0, by have := sixteen_le_two_pow hn; dsimp only [workDim]; omega⟩
    matComm (elemDiag ulow w) (matComm (elemDiag ulow w) (compressedL (slTwistCochain (n + 1)) a0)) =
      matSmul (-1) (elemSkew elow ulow) := by
  intro a0 elow ulow w
  have hel_ne_ul : elow ≠ ulow := by
    intro h; have := congrArg Fin.val h; have := sixteen_le_two_pow hn; dsimp only [elow, ulow, eqLowIdx, embedLower] at *; omega
  have hel_ne_w : elow ≠ w := by
    intro h; have := congrArg Fin.val h; have := sixteen_le_two_pow hn; dsimp only [elow, w, eqLowIdx, embedLower] at *; omega
  have hul_ne_w : ulow ≠ w := by
    intro h; have := congrArg Fin.val h; have := sixteen_le_two_pow hn; dsimp only [ulow, w, embedLower] at *; omega
  obtain ⟨hrow_el, hcol_el⟩ := eqLow_axis0_entries n hn
  obtain ⟨hw_row, hw_col⟩ := compressedL_axis0_w0_zero n hn
  obtain ⟨hul_row, hul_col⟩ := compressedL_axis0_ulow_off_eq n hn
  funext i j; rw [double_comm_elemDiag_apply]; dsimp only [diagWeight, matSmul, elemSkew, matSub, elemE]
  by_cases hie : i = elow
  · rw [hie, hrow_el j, ite_inst_false hel_ne_ul, ite_inst_false hel_ne_w,
        ite_inst_false (fun h : elow = ulow ∧ j = elow => hel_ne_ul h.1)]
    by_cases hju : j = ulow
    · rw [ite_eq_left' hju (-1 : Int) 0, ite_inst_true hju, ite_inst_false (fun h => hul_ne_w (hju.symm.trans h)), ite_inst_true ⟨rfl, hju⟩]; decide
    · rw [ite_eq_right' hju (-1 : Int) 0, ite_inst_false hju, ite_inst_false (fun h : elow = elow ∧ j = ulow => hju h.2)]; simp only [Int.mul_zero, Int.sub_self]
  · by_cases hje : j = elow
    · rw [hje, hcol_el i, ite_inst_false hel_ne_ul, ite_inst_false hel_ne_w,
          ite_inst_false (fun h : i = elow ∧ elow = ulow => hel_ne_ul h.2)]
      by_cases hiu : i = ulow
      · rw [ite_inst_true hiu, ite_inst_false (fun h => hul_ne_w (hiu.symm.trans h)), ite_inst_true ⟨hiu, rfl⟩]; decide
      · rw [ite_inst_false hiu, ite_inst_false (fun h : i = ulow ∧ elow = elow => hiu h.1)]; simp only [Int.mul_zero, Int.sub_self]
    · rw [ite_inst_false (fun h : i = elow ∧ j = ulow => hie h.1), ite_inst_false (fun h : i = ulow ∧ j = elow => hje h.2)]
      by_cases hiu : i = ulow
      · rw [hiu, hul_row j hje]; simp only [Int.mul_zero, Int.sub_self]
      · by_cases hju : j = ulow
        · rw [hju, hul_col i hie]; simp only [Int.mul_zero, Int.sub_self]
        · rw [ite_inst_false hiu, ite_inst_false hju]
          by_cases hiw : i = w
          · rw [hiw, hw_row j]; simp only [Int.mul_zero, Int.sub_self]
          · by_cases hjw : j = w
            · rw [hjw, hw_col i]; simp only [Int.mul_zero, Int.sub_self]
            · rw [ite_inst_false hiw, ite_inst_false hjw]; simp only [Int.zero_mul, Int.mul_zero, Int.sub_self]

theorem build_eq_low_bridge_succ (n : Nat) (hn : 4 ≤ n)
    (hlow : ∀ u v : WorkIdx n, DyadicSkewReach (CompressedGen (slTwistCochain (n + 1))) (embedLower u) (embedLower v)) :
    let ulow : WorkIdx n := ⟨2 ^ n - 3, by have := sixteen_le_two_pow hn; dsimp only [workDim]; omega⟩
    DyadicSkewReach (CompressedGen (slTwistCochain (n + 1))) (eqLowIdx n (by omega)) (embedLower ulow) := by
  intro ulow
  let w : WorkIdx n := ⟨0, by have := sixteen_le_two_pow hn; dsimp only [workDim]; omega⟩
  have hne : ulow ≠ w := by
    intro h; have := congrArg Fin.val h; have := sixteen_le_two_pow hn; dsimp only [ulow, w] at *; omega
  have hH := lower_elemDiag_of_hlow n hn hlow ulow w hne
  let a0 : Fin (n + 1) := ⟨0, by omega⟩
  have hc1 := DyadicLieSpan.comm hH (DyadicLieSpan.of_gen (CompressedGen.left a0))
  have hc2 := DyadicLieSpan.comm hH hc1
  rw [double_comm_elemDiag_eqLow_axis0 n hn] at hc2
  have hflip : matSmul (-1) (matSmul (-1) (elemSkew (eqLowIdx n (by omega)) (embedLower ulow))) =
      elemSkew (eqLowIdx n (by omega)) (embedLower ulow) := by
    funext i j; dsimp only [matSmul]; omega
  have hc3 := DyadicLieSpan.smul (-1) hc2
  rwa [hflip] at hc3

-- === [RANKJUMP-BLOCK 25-4A-1 START: Побитовые формулы и знаки T_{2,1} на верхнем экваторе] ===

private theorem two_pow_and_seven_zero {n : Nat} (hn : 4 ≤ n) :
    (2 ^ n) &&& 7 = 0 := by
  have h8 : 2 ^ n = 8 * 2 ^ (n - 3) := by
    rw [← (by decide : 2 ^ 3 = 8), Nat.mul_comm, ← Nat.pow_add, Nat.sub_add_cancel (by omega : 3 ≤ n)]
  apply Nat.eq_of_testBit_eq; intro k; rw [Nat.testBit_and]
  rcases (by omega : k = 0 ∨ k = 1 ∨ k = 2 ∨ 3 ≤ k) with rfl | rfl | rfl | hk3
  · rw [Nat.testBit_zero]; simp only [decide_eq_false (by omega : (2 ^ n) % 2 ≠ 1)]; decide
  · rw [Nat.testBit_eq_decide_div_mod_eq]; simp only [decide_eq_false (by omega : ((2 ^ n) / 2 ^ 1) % 2 ≠ 1)]; decide
  · rw [Nat.testBit_eq_decide_div_mod_eq]; simp only [decide_eq_false (by omega : ((2 ^ n) / 2 ^ 2) % 2 ≠ 1)]; decide
  · have hlt : 7 < 2 ^ k := Nat.lt_of_lt_of_le (by decide : 7 < 2 ^ 3)
      (Nat.pow_le_pow_right (by decide : 1 ≤ 2) hk3)
    have h7 : (7 : Nat).testBit k = false := by
      rw [Nat.testBit_eq_decide_div_mod_eq, Nat.div_eq_of_lt hlt]; rfl
    rw [h7, Bool.and_false, Nat.testBit_eq_decide_div_mod_eq, Nat.div_eq_of_lt (by omega : 0 < 2 ^ k)]; rfl

private theorem two_pow_add_one_and_seven {n : Nat} (hn : 4 ≤ n) :
    (2 ^ n + 1) &&& 7 = 1 := by
  have h8 : 2 ^ n = 8 * 2 ^ (n - 3) := by
    rw [← (by decide : 2 ^ 3 = 8), Nat.mul_comm, ← Nat.pow_add, Nat.sub_add_cancel (by omega : 3 ≤ n)]
  apply Nat.eq_of_testBit_eq; intro k; rw [Nat.testBit_and]
  rcases (by omega : k = 0 ∨ k = 1 ∨ k = 2 ∨ 3 ≤ k) with rfl | rfl | rfl | hk3
  · rw [Nat.testBit_zero, Nat.testBit_zero]; simp only [decide_eq_true (by omega : (2 ^ n + 1) % 2 = 1)]; decide
  · rw [Nat.testBit_eq_decide_div_mod_eq]; simp only [decide_eq_false (by omega : ((2 ^ n + 1) / 2 ^ 1) % 2 ≠ 1)]; decide
  · rw [Nat.testBit_eq_decide_div_mod_eq]; simp only [decide_eq_false (by omega : ((2 ^ n + 1) / 2 ^ 2) % 2 ≠ 1)]; decide
  · have hlt : 7 < 2 ^ k := Nat.lt_of_lt_of_le (by decide : 7 < 2 ^ 3)
      (Nat.pow_le_pow_right (by decide : 1 ≤ 2) hk3)
    have h7 : (7 : Nat).testBit k = false := by
      rw [Nat.testBit_eq_decide_div_mod_eq, Nat.div_eq_of_lt hlt]; rfl
    rw [h7, Bool.and_false, Nat.testBit_eq_decide_div_mod_eq, Nat.div_eq_of_lt (by omega : 1 < 2 ^ k)]; rfl

private theorem slTwistCochain_one_two_pow {n : Nat} (hn : 4 ≤ n) :
    slTwistCochain (n + 1) ⟨1, by have := sixteen_le_two_pow hn; rw [Nat.pow_succ]; omega⟩
      ⟨2 ^ n, two_pow_lt_two_pow_succ n⟩ = 1 := by
  rw [slTwistCochain_mod8]; dsimp only; rw [two_pow_and_seven_zero hn]; decide

private theorem slTwistCochain_one_two_pow_add_one {n : Nat} (hn : 4 ≤ n) :
    slTwistCochain (n + 1) ⟨1, by have := sixteen_le_two_pow hn; rw [Nat.pow_succ]; omega⟩
      ⟨2 ^ n + 1, by have := sixteen_le_two_pow hn; rw [Nat.pow_succ]; omega⟩ = -1 := by
  rw [slTwistCochain_mod8]; dsimp only; rw [two_pow_add_one_and_seven hn]; decide

-- === [RANKJUMP-BLOCK 25-4B-1 START: Строка и столбец uhigh в L_0^{(n+1)} вне экватора ehigh] ===

private theorem compressedL_axis0_uhigh_off_eq (n : Nat) (hn : 4 ≤ n) :
    let a0 : Fin (n + 1) := ⟨0, by omega⟩
    let ehigh : WorkIdx (n + 1) := eqHighIdx n (by omega)
    let uhigh : WorkIdx (n + 1) := embedUpper ⟨0, by have := sixteen_le_two_pow hn; dsimp only [workDim]; omega⟩
    (∀ j : WorkIdx (n + 1), j ≠ ehigh → compressedL (slTwistCochain (n + 1)) a0 uhigh j = 0) ∧
    (∀ i : WorkIdx (n + 1), i ≠ ehigh → compressedL (slTwistCochain (n + 1)) a0 i uhigh = 0) := by
  intro a0 ehigh uhigh
  have heh_val : ehigh.val + 1 = 2 ^ n := by have := sixteen_le_two_pow hn; dsimp only [ehigh, eqHighIdx]; omega
  have huh_val : uhigh.val + 1 = 2 ^ n + 1 := by dsimp only [uhigh, embedUpper]; omega
  have hxor1 : (2 ^ n) ^^^ 1 = 2 ^ n + 1 :=
    (xor_two_pow_of_lt (by have := sixteen_le_two_pow hn; omega : 1 < 2 ^ n)).trans (Nat.add_comm 1 (2 ^ n))
  have hxor2 : (2 ^ n + 1) ^^^ 1 = 2 ^ n := by
    have h0 := congrArg (· ^^^ 1) hxor1
    rw [Nat.xor_assoc, Nat.xor_self, Nat.xor_zero] at h0; exact h0.symm
  refine ⟨fun j hje => ?_, fun i hie => ?_⟩
  · dsimp only [compressedL, a0, basisCubeIdx, workToCubeIdx]; apply ite_eq_right; intro hc
    rw [huh_val] at hc
    have h1 := (nat_xor_cancel_left (1 <<< 0) (j.val + 1)).symm.trans (congrArg ((1 <<< 0) ^^^ ·) hc)
    rw [Nat.xor_comm (1 <<< 0) (2 ^ n + 1), (by decide : (1 <<< 0 : Nat) = 1), hxor2] at h1
    exact hje (Fin.ext (by dsimp only [ehigh, eqHighIdx]; omega))
  · dsimp only [compressedL, a0, basisCubeIdx, workToCubeIdx]; apply ite_eq_right; intro hc
    rw [huh_val] at hc
    rw [Nat.xor_comm (1 <<< 0) (2 ^ n + 1), (by decide : (1 <<< 0 : Nat) = 1), hxor2] at hc
    exact hie (Fin.ext (by dsimp only [ehigh, eqHighIdx]; omega))

-- === [RANKJUMP-BLOCK 25-4B-2 START: Диагональный базис верхнего слоя из hlow и hup] ===

private theorem matComm_elemDiag_elemSkew_cross {m : Nat} (p q r : Fin m)
    (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r) :
    matComm (elemDiag p q) (elemSkew p r) = elemSym p r := by
  dsimp only [matComm, elemDiag, elemSkew]
  rw [matMul_sub_left (elemE p p) (elemE q q) (matSub (elemE p r) (elemE r p)),
      matMul_sub_right (elemE p p) (elemE p r) (elemE r p),
      matMul_sub_right (elemE q q) (elemE p r) (elemE r p),
      matMul_sub_left (elemE p r) (elemE r p) (matSub (elemE p p) (elemE q q)),
      matMul_sub_right (elemE p r) (elemE p p) (elemE q q),
      matMul_sub_right (elemE r p) (elemE p p) (elemE q q),
      matMul_elemE_eq p p r, matMul_elemE_ne p p r p hpr,
      matMul_elemE_ne q q p r hpq.symm, matMul_elemE_ne q q r p hqr,
      matMul_elemE_ne p r p p hpr.symm, matMul_elemE_ne p r q q hqr.symm,
      matMul_elemE_eq r p p, matMul_elemE_ne r p q q hpq]
  funext i j; dsimp only [matAdd, matSub, elemSym]; omega

theorem upper_elemDiag_of_hlow_hup (n : Nat) (hn : 4 ≤ n)
    (hlow : ∀ u v : WorkIdx n, DyadicSkewReach (CompressedGen (slTwistCochain (n + 1))) (embedLower u) (embedLower v))
    (hup : ∀ u v : WorkIdx n, DyadicSkewReach (CompressedGen (slTwistCochain (n + 1))) (embedUpper u) (embedUpper v))
    (a b : WorkIdx n) :
    DyadicLieSpan (CompressedGen (slTwistCochain (n + 1))) (elemDiag (embedUpper a) (embedUpper b)) := by
  let z₀ : WorkIdx n := ⟨0, by have := sixteen_le_two_pow hn; dsimp only [workDim]; omega⟩
  let a₁ : WorkIdx n := ⟨1, by have := sixteen_le_two_pow hn; dsimp only [workDim]; omega⟩
  have hz₀_a₁ : z₀ ≠ a₁ := by intro h; have := congrArg Fin.val h; dsimp only [z₀, a₁] at this; omega
  have hH₀ := lower_elemDiag_of_hlow n hn hlow z₀ a₁ hz₀_a₁
  have hbr := build_interlayer_bridge_succ n hn hlow hup
  have hcross : ∀ x : WorkIdx n, DyadicLieSpan (CompressedGen (slTwistCochain (n + 1)))
      (elemDiag (embedLower z₀) (embedUpper x)) := by
    intro x
    have hsk : DyadicSkewReach (CompressedGen (slTwistCochain (n + 1))) (embedLower z₀) (embedUpper x) := by
      dsimp only [DyadicSkewReach] at hbr ⊢
      by_cases hxz : x = z₀
      · have hgoal : elemSkew (embedLower z₀) (embedUpper x) = elemSkew (embedLower z₀) (embedUpper z₀) :=
          congrArg (fun u => elemSkew (embedLower z₀) (embedUpper u)) hxz
        rwa [hgoal]
      · have hc := DyadicLieSpan.comm hbr (hup z₀ x)
        rwa [comm_elemSkew_chain (embedLower z₀) (embedUpper z₀) (embedUpper x)
          (embedLower_ne_embedUpper z₀ z₀) (embedLower_ne_embedUpper z₀ x)
          (fun h => hxz (embedUpper_inj h).symm)] at hc
    have hsym := DyadicLieSpan.comm hH₀ hsk
    rw [matComm_elemDiag_elemSkew_cross (embedLower z₀) (embedLower a₁) (embedUpper x)
      (fun h => hz₀_a₁ (embedLower_inj h)) (embedLower_ne_embedUpper z₀ x)
      (embedLower_ne_embedUpper a₁ x)] at hsym
    have hd2 := DyadicLieSpan.smul (-1) (DyadicLieSpan.comm hsym hsk)
    rw [comm_elemSym_elemSkew_diag (embedLower z₀) (embedUpper x) (embedLower_ne_embedUpper z₀ x)] at hd2
    have hpos : matSmul (-1) (matSmul (-2) (elemDiag (embedLower z₀) (embedUpper x))) =
        matSmul 2 (elemDiag (embedLower z₀) (embedUpper x)) := by funext i j; dsimp only [matSmul]; omega
    rw [hpos] at hd2; exact DyadicLieSpan.div2 hd2
  have hdiff := DyadicLieSpan.add (hcross b) (DyadicLieSpan.smul (-1) (hcross a))
  have heq : matAdd (elemDiag (embedLower z₀) (embedUpper b))
      (matSmul (-1) (elemDiag (embedLower z₀) (embedUpper a))) =
      elemDiag (embedUpper a) (embedUpper b) := by funext i j; dsimp only [matAdd, matSmul, elemDiag, matSub]; omega
  rwa [heq] at hdiff

-- === [RANKJUMP-BLOCK 25-4B-3-1 START: Локализация строки/столбца w1 = embedUpper 1 в L_0^{(n+1)}] ===

private theorem compressedL_axis0_w1_support (n : Nat) (hn : 4 ≤ n) :
    let a0 : Fin (n + 1) := ⟨0, by omega⟩
    let w1 : WorkIdx (n + 1) := embedUpper ⟨1, by have := sixteen_le_two_pow hn; dsimp only [workDim]; omega⟩
    let w1' : WorkIdx (n + 1) := embedUpper ⟨2, by have := sixteen_le_two_pow hn; dsimp only [workDim]; omega⟩
    (∀ j : WorkIdx (n + 1), j ≠ w1' → compressedL (slTwistCochain (n + 1)) a0 w1 j = 0) ∧
    (∀ i : WorkIdx (n + 1), i ≠ w1' → compressedL (slTwistCochain (n + 1)) a0 i w1 = 0) := by
  intro a0 w1 w1'
  have hw1_val : w1.val + 1 = 2 + 2 ^ n := by dsimp only [w1, embedUpper]; omega
  have hxor1 : (1 <<< 0) ^^^ (2 + 2 ^ n) = 3 + 2 ^ n := by
    have hlt : 2 < 2 ^ n := by have := sixteen_le_two_pow hn; omega
    have h0 := xor_add_two_pow_of_lt (by omega : 0 < n) hlt
    have h2 : (1 <<< 0) ^^^ 2 = 3 := by decide
    rw [h2] at h0; exact h0
  refine ⟨fun j hj => ?_, fun i hi => ?_⟩
  · dsimp only [compressedL, a0, basisCubeIdx, workToCubeIdx]; apply ite_eq_right; intro hc
    rw [hw1_val] at hc
    have h1 := (nat_xor_cancel_left (1 <<< 0) (j.val + 1)).symm.trans (congrArg ((1 <<< 0) ^^^ ·) hc)
    rw [hxor1] at h1
    exact hj (Fin.ext (by dsimp only [w1', embedUpper]; omega))
  · dsimp only [compressedL, a0, basisCubeIdx, workToCubeIdx]; apply ite_eq_right; intro hc
    rw [hw1_val] at hc
    rw [hxor1] at hc
    exact hi (Fin.ext (by dsimp only [w1', embedUpper]; omega))
-- === [RANKJUMP-BLOCK 25-4A-2 START: Матричные элементы L_0 на верхнем экваторе ehigh и uhigh] ===

theorem eqHigh_axis0_entries (n : Nat) (hn : 4 ≤ n) :
    let a0 : Fin (n + 1) := ⟨0, by omega⟩
    let ehigh : WorkIdx (n + 1) := eqHighIdx n (by omega)
    let uhigh : WorkIdx (n + 1) := embedUpper ⟨0, by have := sixteen_le_two_pow hn; dsimp only [workDim]; omega⟩
    (∀ q : WorkIdx (n + 1), compressedL (slTwistCochain (n + 1)) a0 ehigh q = if q = uhigh then -1 else 0) ∧
    (∀ p : WorkIdx (n + 1), compressedL (slTwistCochain (n + 1)) a0 p ehigh = if p = uhigh then 1 else 0) := by
  intro a0 ehigh uhigh
  have heh_val : ehigh.val + 1 = 2 ^ n := by have := sixteen_le_two_pow hn; dsimp only [ehigh, eqHighIdx]; omega
  have huh_val : uhigh.val + 1 = 2 ^ n + 1 := by dsimp only [uhigh, embedUpper]; omega
  have hxor1 : (2 ^ n) ^^^ 1 = 2 ^ n + 1 :=
    (xor_two_pow_of_lt (by have := sixteen_le_two_pow hn; omega : 1 < 2 ^ n)).trans (Nat.add_comm 1 (2 ^ n))
  have hxor2 : (2 ^ n + 1) ^^^ 1 = 2 ^ n := by
    have h0 := congrArg (· ^^^ 1) hxor1
    rw [Nat.xor_assoc, Nat.xor_self, Nat.xor_zero] at h0; exact h0.symm
  refine ⟨fun q => ?_, fun p => ?_⟩
  · dsimp only [compressedL, a0, basisCubeIdx, workToCubeIdx]
    by_cases hq : q = uhigh
    · have hcond : ((1 <<< 0) ^^^ (q.val + 1)) = ehigh.val + 1 := by
        rw [hq, huh_val, heh_val, Nat.xor_comm (1 <<< 0) (2 ^ n + 1), (by decide : (1 <<< 0 : Nat) = 1)]; exact hxor2
      have hq_val : q.val + 1 = 2 ^ n + 1 := (congrArg (fun x : WorkIdx (n + 1) => x.val + 1) hq).trans huh_val
      rw [ite_eq_left hq, ite_eq_left hcond]
      exact (congrArg (fun x => slTwistCochain (n + 1) x _) (Fin.ext (by decide : (1 <<< 0 : Nat) = 1))).trans
        ((congrArg (slTwistCochain (n + 1) ⟨1, by have := sixteen_le_two_pow hn; rw [Nat.pow_succ]; omega⟩)
          (Fin.ext hq_val)).trans (slTwistCochain_one_two_pow_add_one hn))
    · rw [ite_eq_right hq]; apply ite_eq_right; intro hc
      rw [heh_val] at hc
      have h1 := (nat_xor_cancel_left (1 <<< 0) (q.val + 1)).symm.trans (congrArg ((1 <<< 0) ^^^ ·) hc)
      rw [Nat.xor_comm (1 <<< 0) (2 ^ n), (by decide : (1 <<< 0 : Nat) = 1), hxor1] at h1
      exact hq (Fin.ext (by dsimp only [uhigh, embedUpper]; omega))
  · dsimp only [compressedL, a0, basisCubeIdx, workToCubeIdx]
    by_cases hp' : p = uhigh
    · have hcond : ((1 <<< 0) ^^^ (ehigh.val + 1)) = p.val + 1 := by
        rw [hp', huh_val, heh_val, Nat.xor_comm (1 <<< 0) (2 ^ n), (by decide : (1 <<< 0 : Nat) = 1)]; exact hxor1
      rw [ite_eq_left hp', ite_eq_left hcond]
      exact (congrArg (fun x => slTwistCochain (n + 1) x _) (Fin.ext (by decide : (1 <<< 0 : Nat) = 1))).trans
        ((congrArg (slTwistCochain (n + 1) ⟨1, by have := sixteen_le_two_pow hn; rw [Nat.pow_succ]; omega⟩)
          (Fin.ext heh_val)).trans (slTwistCochain_one_two_pow hn))
    · rw [ite_eq_right hp']; apply ite_eq_right; intro hc
      rw [heh_val, Nat.xor_comm (1 <<< 0) (2 ^ n), (by decide : (1 <<< 0 : Nat) = 1), hxor1] at hc
      exact hp' (Fin.ext (by dsimp only [uhigh, embedUpper]; omega))


-- === [RANKJUMP-BLOCK 25-4B-3-2 START: Выделение экваториального моста heq_high] ===

private theorem filter_elemDiag_eqHigh_axis0 (n : Nat) (hn : 4 ≤ n) :
    let a0 : Fin (n + 1) := ⟨0, by omega⟩
    let ehigh : WorkIdx (n + 1) := eqHighIdx n (by omega)
    let uhigh : WorkIdx (n + 1) := embedUpper ⟨0, by have := sixteen_le_two_pow hn; dsimp only [workDim]; omega⟩
    let w1 : WorkIdx (n + 1) := embedUpper ⟨1, by have := sixteen_le_two_pow hn; dsimp only [workDim]; omega⟩
    let w2 : WorkIdx (n + 1) := embedUpper ⟨3, by have := sixteen_le_two_pow hn; dsimp only [workDim]; omega⟩
    matComm (elemDiag uhigh w2) (matComm (elemDiag uhigh w1) (compressedL (slTwistCochain (n + 1)) a0)) =
      matSmul (-1) (elemSkew ehigh uhigh) := by
  intro a0 ehigh uhigh w1 w2
  have heh_uh : ehigh ≠ uhigh := by intro h; have := congrArg Fin.val h; have := sixteen_le_two_pow hn; dsimp only [ehigh, uhigh, eqHighIdx, embedUpper] at *; omega
  have heh_w1 : ehigh ≠ w1 := by intro h; have := congrArg Fin.val h; have := sixteen_le_two_pow hn; dsimp only [ehigh, w1, eqHighIdx, embedUpper] at *; omega
  have heh_w2 : ehigh ≠ w2 := by intro h; have := congrArg Fin.val h; have := sixteen_le_two_pow hn; dsimp only [ehigh, w2, eqHighIdx, embedUpper] at *; omega
  have huh_w1 : uhigh ≠ w1 := by intro h; have := congrArg Fin.val h; dsimp only [uhigh, w1, embedUpper] at *; omega
  have huh_w2 : uhigh ≠ w2 := by intro h; have := congrArg Fin.val h; dsimp only [uhigh, w2, embedUpper] at *; omega
  let w1' : WorkIdx (n + 1) := embedUpper ⟨2, by have := sixteen_le_two_pow hn; dsimp only [workDim]; omega⟩
  have hw1'_w2 : w1' ≠ w2 := by intro h; have := congrArg Fin.val h; dsimp only [w1', w2, embedUpper] at *; omega
  have hw1_w2 : w1 ≠ w2 := by intro h; have := congrArg Fin.val h; dsimp only [w1, w2, embedUpper] at *; omega
  obtain ⟨hrow_eh, hcol_eh⟩ := eqHigh_axis0_entries n hn
  obtain ⟨huh_row, huh_col⟩ := compressedL_axis0_uhigh_off_eq n hn
  obtain ⟨hw1_row, hw1_col⟩ := compressedL_axis0_w1_support n hn
  funext i j; rw [matComm_elemDiag_eq_diagWeight, matComm_elemDiag_eq_diagWeight]
  dsimp only [diagWeight, matSmul, elemSkew, matSub, elemE]
  by_cases hie : i = ehigh
  · rw [hie, hrow_eh j, ite_inst_false heh_uh, ite_inst_false heh_w1, ite_inst_false heh_w2, ite_inst_false (fun h : ehigh = uhigh ∧ j = ehigh => heh_uh h.1)]
    by_cases hju : j = uhigh
    · rw [ite_eq_left' hju (-1 : Int) 0, ite_inst_true hju, ite_inst_false (fun h => huh_w1 (hju.symm.trans h)), ite_inst_false (fun h => huh_w2 (hju.symm.trans h)), ite_inst_true ⟨rfl, hju⟩]; decide
    · rw [ite_eq_right' hju (-1 : Int) 0, ite_inst_false hju, ite_inst_false (fun h : ehigh = ehigh ∧ j = uhigh => hju h.2)]; simp only [Int.mul_zero, Int.sub_self]
  · by_cases hje : j = ehigh
    · rw [hje, hcol_eh i, ite_inst_false heh_uh, ite_inst_false heh_w1, ite_inst_false heh_w2, ite_inst_false (fun h : i = ehigh ∧ ehigh = uhigh => heh_uh h.2)]
      by_cases hiu : i = uhigh
      · rw [ite_inst_true hiu, ite_inst_false (fun h => huh_w1 (hiu.symm.trans h)), ite_inst_false (fun h => huh_w2 (hiu.symm.trans h)), ite_inst_true ⟨hiu, rfl⟩]; decide
      · rw [ite_inst_false hiu, ite_inst_false (fun h : i = uhigh ∧ ehigh = ehigh => hiu h.1)]; simp only [Int.mul_zero, Int.sub_self]
    · rw [ite_inst_false (fun h : i = ehigh ∧ j = uhigh => hie h.1), ite_inst_false (fun h : i = uhigh ∧ j = ehigh => hje h.2)]
      by_cases hiu : i = uhigh
      · rw [hiu, huh_row j hje]; simp only [Int.mul_zero, Int.sub_self]
      · by_cases hju : j = uhigh
        · rw [hju, huh_col i hie]; simp only [Int.mul_zero, Int.sub_self]
        · rw [ite_inst_false hiu, ite_inst_false hju]
          by_cases hiw1 : i = w1
          · by_cases hjw1' : j = w1'
            · rw [hiw1, hjw1', ite_inst_false hw1'_w2, ite_inst_false hw1_w2]; simp only [Int.sub_self, Int.zero_mul, Int.mul_zero]
            · rw [hiw1, hw1_row j hjw1']; simp only [Int.mul_zero, Int.sub_self]
          · by_cases hjw1 : j = w1
            · by_cases hiw1' : i = w1'
              · rw [hiw1', hjw1, ite_inst_false hw1'_w2, ite_inst_false hw1_w2]; simp only [Int.sub_self, Int.zero_mul, Int.mul_zero]
              · rw [hjw1, hw1_col i hiw1']; simp only [Int.mul_zero, Int.sub_self]
            · rw [ite_inst_false hiw1, ite_inst_false hjw1]; simp only [Int.sub_self, Int.zero_mul, Int.mul_zero]

theorem build_eq_high_bridge_succ (n : Nat) (hn : 4 ≤ n)
    (hlow : ∀ u v : WorkIdx n, DyadicSkewReach (CompressedGen (slTwistCochain (n + 1))) (embedLower u) (embedLower v))
    (hup : ∀ u v : WorkIdx n, DyadicSkewReach (CompressedGen (slTwistCochain (n + 1))) (embedUpper u) (embedUpper v)) :
    let uhigh : WorkIdx n := ⟨0, by have := sixteen_le_two_pow hn; dsimp only [workDim]; omega⟩
    DyadicSkewReach (CompressedGen (slTwistCochain (n + 1))) (eqHighIdx n (by omega)) (embedUpper uhigh) := by
  intro uhigh
  let w1 : WorkIdx n := ⟨1, by have := sixteen_le_two_pow hn; dsimp only [workDim]; omega⟩
  let w2 : WorkIdx n := ⟨3, by have := sixteen_le_two_pow hn; dsimp only [workDim]; omega⟩
  have hH1 := upper_elemDiag_of_hlow_hup n hn hlow hup uhigh w1
  have hH2 := upper_elemDiag_of_hlow_hup n hn hlow hup uhigh w2
  let a0 : Fin (n + 1) := ⟨0, by omega⟩
  have hc1 := DyadicLieSpan.comm hH1 (DyadicLieSpan.of_gen (CompressedGen.left a0))
  have hc2 := DyadicLieSpan.comm hH2 hc1
  rw [filter_elemDiag_eqHigh_axis0 n hn] at hc2
  have hflip : matSmul (-1) (matSmul (-1) (elemSkew (eqHighIdx n (by omega)) (embedUpper uhigh))) =
      elemSkew (eqHighIdx n (by omega)) (embedUpper uhigh) := by funext i j; dsimp only [matSmul]; omega
  have hc3 := DyadicLieSpan.smul (-1) hc2
  rwa [hflip] at hc3

-- === [RANKJUMP-BLOCK 26-1 START: Блочно-диагональность генераторов при k + 1 < n] ===

def isLowerSide (n : Nat) (i : WorkIdx (n + 1)) : Bool :=
  decide (i.val + 1 < 2 ^ n)

private theorem nat_xor_lt_two_pow_of_lt {n x y : Nat} (hx : x < 2 ^ n) (hy : y < 2 ^ n) :
    x ^^^ y < 2 ^ n := by
  have hsr : (x ^^^ y) >>> n = 0 := by
    apply Nat.eq_of_testBit_eq; intro k
    have hx' : x < 2 ^ (n + k) := Nat.lt_of_lt_of_le hx (Nat.pow_le_pow_right (by decide : 1 ≤ 2) (by omega))
    have hy' : y < 2 ^ (n + k) := Nat.lt_of_lt_of_le hy (Nat.pow_le_pow_right (by decide : 1 ≤ 2) (by omega))
    rw [Nat.testBit_shiftRight, Nat.testBit_xor,
        Nat.testBit_eq_decide_div_mod_eq, Nat.div_eq_of_lt hx',
        Nat.testBit_eq_decide_div_mod_eq, Nat.div_eq_of_lt hy',
        Nat.testBit_eq_decide_div_mod_eq, Nat.div_eq_of_lt (Nat.pow_pos (n := k) (by decide : 0 < 2))]; rfl
  rw [Nat.shiftRight_eq_div_pow] at hsr
  have hdm := Nat.div_add_mod (x ^^^ y) (2 ^ n)
  have hml := Nat.mod_lt (x ^^^ y) (Nat.pow_pos (n := n) (by decide : 0 < 2))
  rw [hsr] at hdm; omega

private theorem xor_shift_preserves_lowerSide (n : Nat) (k : Fin n) (hk : k.val + 1 < n)
    {i j : WorkIdx (n + 1)} (hc : ((1 <<< (k.val + 1)) ^^^ (j.val + 1)) = i.val + 1) :
    isLowerSide n i = isLowerSide n j := by
  have hshift : 1 <<< (k.val + 1) < 2 ^ n := by
    rw [Nat.one_shiftLeft]; exact Nat.pow_lt_pow_right (by decide : 1 < 2) hk
  have hiff : j.val + 1 < 2 ^ n ↔ i.val + 1 < 2 ^ n := by
    refine ⟨fun hj => by rw [← hc]; exact nat_xor_lt_two_pow_of_lt hshift hj, fun hi => ?_⟩
    have h1 := (nat_xor_cancel_left (1 <<< (k.val + 1)) (j.val + 1)).symm.trans
      (congrArg ((1 <<< (k.val + 1)) ^^^ ·) hc)
    rw [h1]; exact nat_xor_lt_two_pow_of_lt hshift hi
  dsimp only [isLowerSide]
  by_cases hi : i.val + 1 < 2 ^ n
  · have hj := hiff.mpr hi; simp only [hi, hj, decide_true]
  · have hj : ¬(j.val + 1 < 2 ^ n) := fun h => hi (hiff.mp h); simp only [hi, hj, decide_false]

private theorem compressedL_side_block_diag (n : Nat) (k : Fin n) (hk : k.val + 1 < n)
    (i j : WorkIdx (n + 1)) (hside : isLowerSide n i ≠ isLowerSide n j) :
    compressedL (slTwistCochain (n + 1)) ⟨k.val + 1, by omega⟩ i j = 0 := by
  dsimp only [compressedL, basisCubeIdx, workToCubeIdx]; apply ite_eq_right; intro hc
  exact absurd (xor_shift_preserves_lowerSide n k hk hc) hside

private theorem compressedR_side_block_diag (n : Nat) (k : Fin n) (hk : k.val + 1 < n)
    (i j : WorkIdx (n + 1)) (hside : isLowerSide n i ≠ isLowerSide n j) :
    compressedR (slTwistCochain (n + 1)) ⟨k.val + 1, by omega⟩ i j = 0 := by
  dsimp only [compressedR, basisCubeIdx, workToCubeIdx]; apply ite_eq_right; intro hc
  exact absurd (xor_shift_preserves_lowerSide n k hk ((Nat.xor_comm _ _).trans hc)) hside

-- === [RANKJUMP-BLOCK 26-2-1 START: Очистка экватора stripEq и связь с liftLower + liftUpper] ===

def isEqIdx (n : Nat) (hn : 4 ≤ n) (i : WorkIdx (n + 1)) : Bool :=
  decide (i = eqLowIdx n (by omega) ∨ i = eqHighIdx n (by omega))

def stripEq (n : Nat) (hn : 4 ≤ n) (M : WorkIdx (n + 1) → WorkIdx (n + 1) → Int) :
    WorkIdx (n + 1) → WorkIdx (n + 1) → Int :=
  fun i j => if isEqIdx n hn i || isEqIdx n hn j then 0 else M i j

private theorem lift_zero_on_eq (n : Nat) (hn : 4 ≤ n) (A : WorkIdx n → WorkIdx n → Int) {p q : WorkIdx (n + 1)}
    (hpq : p = eqLowIdx n (by omega) ∨ p = eqHighIdx n (by omega) ∨
           q = eqLowIdx n (by omega) ∨ q = eqHighIdx n (by omega)) :
    liftLower A p q = 0 ∧ liftUpper A p q = 0 := by
  have hp := sixteen_le_two_pow hn
  refine ⟨?_, ?_⟩
  · dsimp only [liftLower]
    by_cases h1 : p.val < workDim n
    · by_cases h2 : q.val < workDim n
      · exfalso; rcases hpq with h | h | h | h <;> have hv := congrArg Fin.val h <;>
          dsimp only [workDim, eqLowIdx, eqHighIdx] at * <;> omega
      · rw [dite_eq_left h1, dite_eq_right h2]
    · rw [dite_eq_right h1]
  · by_cases h1 : 2 ^ n ≤ p.val <;> by_cases h2 : 2 ^ n ≤ q.val
    · exfalso; rcases hpq with h | h | h | h <;> have hv := congrArg Fin.val h <;>
        dsimp only [eqLowIdx, eqHighIdx] at hv <;> omega
    all_goals (simp_all [liftUpper, workDim]; try (intros; omega))

private theorem stripEq_compressedL_eq_lift (n : Nat) (hn : 4 ≤ n) (k : Fin n) :
    stripEq n hn (compressedL (slTwistCochain (n + 1)) ⟨k.val, by omega⟩) =
      matAdd (liftLower (compressedL (slTwistCochain n) k)) (liftUpper (compressedL (slTwistCochain n) k)) := by
  funext i j; dsimp only [stripEq]
  by_cases heq : isEqIdx n hn i || isEqIdx n hn j
  · rw [ite_eq_left heq]
    have hcases : i = eqLowIdx n (by omega) ∨ i = eqHighIdx n (by omega) ∨
        j = eqLowIdx n (by omega) ∨ j = eqHighIdx n (by omega) := by
      dsimp only [isEqIdx] at heq
      rcases Bool.or_eq_true_iff.mp heq with hi | hj
      · rcases of_decide_eq_true hi with h | h; exact Or.inl h; exact Or.inr (Or.inl h)
      · rcases of_decide_eq_true hj with h | h; exact Or.inr (Or.inr (Or.inl h)); exact Or.inr (Or.inr (Or.inr h))
    obtain ⟨hl, hu⟩ := lift_zero_on_eq n hn (compressedL (slTwistCochain n) k) hcases
    dsimp only [matAdd]; rw [hl, hu]; rfl
  · rw [ite_eq_right heq]; dsimp only [isEqIdx] at heq
    have hni : decide (i = eqLowIdx n (by omega) ∨ i = eqHighIdx n (by omega)) = false := by
      cases h : decide (i = eqLowIdx n (by omega) ∨ i = eqHighIdx n (by omega)) <;> simp_all
    have hnj : decide (j = eqLowIdx n (by omega) ∨ j = eqHighIdx n (by omega)) = false := by
      cases h : decide (j = eqLowIdx n (by omega) ∨ j = eqHighIdx n (by omega)) <;> simp_all
    have hi2 := of_decide_eq_false hni; have hj2 := of_decide_eq_false hnj
    exact compressedL_sl_split_off_eq n hn k i j
      (fun h => hi2 (Or.inl (Fin.ext (by dsimp only [eqLowIdx]; exact h))))
      (fun h => hi2 (Or.inr (Fin.ext (by dsimp only [eqHighIdx]; exact h))))
      (fun h => hj2 (Or.inl (Fin.ext (by dsimp only [eqLowIdx]; exact h))))
      (fun h => hj2 (Or.inr (Fin.ext (by dsimp only [eqHighIdx]; exact h))))

-- === [RANKJUMP-BLOCK 26-2-2 START: Очистка экватора для R и алгебраический вычет] ===

private theorem stripEq_compressedR_eq_lift (n : Nat) (hn : 4 ≤ n) (k : Fin n) :
    stripEq n hn (compressedR (slTwistCochain (n + 1)) ⟨k.val, by omega⟩) =
      matAdd (liftLower (compressedR (slTwistCochain n) k)) (liftUpper (compressedR (slTwistCochain n) k)) := by
  funext i j; dsimp only [stripEq]
  by_cases heq : isEqIdx n hn i || isEqIdx n hn j
  · rw [ite_eq_left heq]
    have hcases : i = eqLowIdx n (by omega) ∨ i = eqHighIdx n (by omega) ∨
        j = eqLowIdx n (by omega) ∨ j = eqHighIdx n (by omega) := by
      dsimp only [isEqIdx] at heq
      rcases Bool.or_eq_true_iff.mp heq with hi | hj
      · rcases of_decide_eq_true hi with h | h; exact Or.inl h; exact Or.inr (Or.inl h)
      · rcases of_decide_eq_true hj with h | h; exact Or.inr (Or.inr (Or.inl h)); exact Or.inr (Or.inr (Or.inr h))
    obtain ⟨hl, hu⟩ := lift_zero_on_eq n hn (compressedR (slTwistCochain n) k) hcases
    dsimp only [matAdd]; rw [hl, hu]; rfl
  · rw [ite_eq_right heq]; dsimp only [isEqIdx] at heq
    have hni : decide (i = eqLowIdx n (by omega) ∨ i = eqHighIdx n (by omega)) = false := by
      cases h : decide (i = eqLowIdx n (by omega) ∨ i = eqHighIdx n (by omega)) <;> simp_all
    have hnj : decide (j = eqLowIdx n (by omega) ∨ j = eqHighIdx n (by omega)) = false := by
      cases h : decide (j = eqLowIdx n (by omega) ∨ j = eqHighIdx n (by omega)) <;> simp_all
    have hi2 := of_decide_eq_false hni; have hj2 := of_decide_eq_false hnj
    exact compressedR_sl_split_off_eq n hn k i j
      (fun h => hi2 (Or.inl (Fin.ext (by dsimp only [eqLowIdx]; exact h))))
      (fun h => hi2 (Or.inr (Fin.ext (by dsimp only [eqHighIdx]; exact h))))
      (fun h => hj2 (Or.inl (Fin.ext (by dsimp only [eqLowIdx]; exact h))))
      (fun h => hj2 (Or.inr (Fin.ext (by dsimp only [eqHighIdx]; exact h))))

private theorem eqLow_skew_reach_all_lower (n : Nat) (hn : 4 ≤ n)
    (hlow : ∀ u v : WorkIdx n, DyadicSkewReach (CompressedGen (slTwistCochain (n + 1))) (embedLower u) (embedLower v))
    (u : WorkIdx n) :
    DyadicSkewReach (CompressedGen (slTwistCochain (n + 1))) (eqLowIdx n (by omega)) (embedLower u) := by
  let ulow : WorkIdx n := ⟨2 ^ n - 3, by have := sixteen_le_two_pow hn; dsimp only [workDim]; omega⟩
  have hbr := build_eq_low_bridge_succ n hn hlow
  by_cases hu : u = ulow
  · dsimp only [DyadicSkewReach] at hbr ⊢
    have hgoal : elemSkew (eqLowIdx n (by omega)) (embedLower u) =
        elemSkew (eqLowIdx n (by omega)) (embedLower ulow) :=
      congrArg (fun x => elemSkew (eqLowIdx n (by omega)) (embedLower x)) hu
    rwa [hgoal]
  · have hc := DyadicLieSpan.comm hbr (hlow ulow u)
    have hne1 : eqLowIdx n (by omega) ≠ embedLower ulow := by
      intro h; have := congrArg Fin.val h; have := sixteen_le_two_pow hn; dsimp only [eqLowIdx, embedLower, ulow] at *; omega
    have hne2 : eqLowIdx n (by omega) ≠ embedLower u := by
      intro h; have := congrArg Fin.val h; have := sixteen_le_two_pow hn
      have hu_lt := u.isLt; dsimp only [eqLowIdx, embedLower, workDim] at *; omega
    rwa [comm_elemSkew_chain (eqLowIdx n (by omega)) (embedLower ulow) (embedLower u)
      hne1 hne2 (fun h => hu (embedLower_inj h).symm)] at hc

-- === [RANKJUMP-BLOCK 26-2-3 START: Верхний экватор и экваториальная компенсация] ===

private theorem eqHigh_skew_reach_all_upper (n : Nat) (hn : 4 ≤ n)
    (hlow : ∀ u v : WorkIdx n, DyadicSkewReach (CompressedGen (slTwistCochain (n + 1))) (embedLower u) (embedLower v))
    (hup : ∀ u v : WorkIdx n, DyadicSkewReach (CompressedGen (slTwistCochain (n + 1))) (embedUpper u) (embedUpper v))
    (u : WorkIdx n) :
    DyadicSkewReach (CompressedGen (slTwistCochain (n + 1))) (eqHighIdx n (by omega)) (embedUpper u) := by
  let uhigh : WorkIdx n := ⟨0, by have := sixteen_le_two_pow hn; dsimp only [workDim]; omega⟩
  have hbr := build_eq_high_bridge_succ n hn hlow hup
  by_cases hu : u = uhigh
  · dsimp only [DyadicSkewReach] at hbr ⊢
    have hgoal : elemSkew (eqHighIdx n (by omega)) (embedUpper u) =
        elemSkew (eqHighIdx n (by omega)) (embedUpper uhigh) :=
      congrArg (fun x => elemSkew (eqHighIdx n (by omega)) (embedUpper x)) hu
    rwa [hgoal]
  · have hc := DyadicLieSpan.comm hbr (hup uhigh u)
    have hne1 : eqHighIdx n (by omega) ≠ embedUpper uhigh := by
      intro h; have := congrArg Fin.val h; have := sixteen_le_two_pow hn; dsimp only [eqHighIdx, embedUpper, uhigh] at *; omega
    have hne2 : eqHighIdx n (by omega) ≠ embedUpper u := by
      intro h; have := congrArg Fin.val h; have := sixteen_le_two_pow hn
      have hu_lt := u.isLt; dsimp only [eqHighIdx, embedUpper, workDim] at *; omega
    rwa [comm_elemSkew_chain (eqHighIdx n (by omega)) (embedUpper uhigh) (embedUpper u)
      hne1 hne2 (fun h => hu (embedUpper_inj h).symm)] at hc

private theorem eqLow_span_of_lowerSide (n : Nat) (hn : 4 ≤ n)
    (hlow : ∀ u v : WorkIdx n, DyadicSkewReach (CompressedGen (slTwistCochain (n + 1))) (embedLower u) (embedLower v))
    (i : WorkIdx (n + 1)) (hside : isLowerSide n i = true) :
    DyadicLieSpan (CompressedGen (slTwistCochain (n + 1))) (elemSkew (eqLowIdx n (by omega)) i) := by
  have hp := sixteen_le_two_pow hn
  dsimp only [isLowerSide] at hside
  have hi_lt : i.val + 1 < 2 ^ n := of_decide_eq_true hside
  by_cases hiel : i = eqLowIdx n (by omega)
  · have hz : elemSkew (eqLowIdx n (by omega)) i = matSmul 0 (elemSkew (eqLowIdx n (by omega)) (embedLower ⟨0, by dsimp only [workDim]; omega⟩)) := by
      rw [hiel]; funext a b; dsimp only [elemSkew, matSub, matSmul]; omega
    rw [hz]; exact DyadicLieSpan.smul 0 (eqLow_skew_reach_all_lower n hn hlow ⟨0, by dsimp only [workDim]; omega⟩)
  · have hne : i.val ≠ 2 ^ n - 2 := fun h => hiel (Fin.ext (by dsimp only [eqLowIdx]; exact h))
    let u : WorkIdx n := ⟨i.val, by dsimp only [workDim]; omega⟩
    have hgoal : elemSkew (eqLowIdx n (by omega)) i = elemSkew (eqLowIdx n (by omega)) (embedLower u) :=
      congrArg (fun x => elemSkew (eqLowIdx n (by omega)) x) (Fin.ext rfl)
    rw [hgoal]; exact eqLow_skew_reach_all_lower n hn hlow u

private theorem eqHigh_span_of_upperSide (n : Nat) (hn : 4 ≤ n)
    (hlow : ∀ u v : WorkIdx n, DyadicSkewReach (CompressedGen (slTwistCochain (n + 1))) (embedLower u) (embedLower v))
    (hup : ∀ u v : WorkIdx n, DyadicSkewReach (CompressedGen (slTwistCochain (n + 1))) (embedUpper u) (embedUpper v))
    (i : WorkIdx (n + 1)) (hside : isLowerSide n i = false) :
    DyadicLieSpan (CompressedGen (slTwistCochain (n + 1))) (elemSkew (eqHighIdx n (by omega)) i) := by
  have hp := sixteen_le_two_pow hn
  have hpow : 2 ^ (n + 1) = 2 ^ n * 2 := Nat.pow_succ 2 n
  dsimp only [isLowerSide] at hside
  have hi_ge : ¬(i.val + 1 < 2 ^ n) := of_decide_eq_false hside
  by_cases hieh : i = eqHighIdx n (by omega)
  · have hz : elemSkew (eqHighIdx n (by omega)) i = matSmul 0 (elemSkew (eqHighIdx n (by omega)) (embedUpper ⟨0, by dsimp only [workDim]; omega⟩)) := by
      rw [hieh]; funext a b; dsimp only [elemSkew, matSub, matSmul]; omega
    rw [hz]; exact DyadicLieSpan.smul 0 (eqHigh_skew_reach_all_upper n hn hlow hup ⟨0, by dsimp only [workDim]; omega⟩)
  · have hne : i.val ≠ 2 ^ n - 1 := fun h => hieh (Fin.ext (by dsimp only [eqHighIdx]; exact h))
    have hi_lt := i.isLt; dsimp only [workDim] at hi_lt
    let u : WorkIdx n := ⟨i.val - 2 ^ n, by dsimp only [workDim]; omega⟩
    have hgoal : elemSkew (eqHighIdx n (by omega)) i = elemSkew (eqHighIdx n (by omega)) (embedUpper u) :=
      congrArg (fun x => elemSkew (eqHighIdx n (by omega)) x) (Fin.ext (by dsimp only [embedUpper, u]; omega))
    rw [hgoal]; exact eqHigh_skew_reach_all_upper n hn hlow hup u

-- === [RANKJUMP-BLOCK 26-2-4 START: Уникальность опоры и знаковая симметрия генераторов] ===

private theorem axis_shift_unique_col {n : Nat} (k : Fin n)
    (M : WorkIdx (n + 1) → WorkIdx (n + 1) → Int)
    (hsupport : ∀ i j : WorkIdx (n + 1), M i j ≠ 0 → ((1 <<< k.val) ^^^ (j.val + 1)) = i.val + 1)
    (r : WorkIdx (n + 1))
    (hr_lt : ((1 <<< k.val) ^^^ (r.val + 1)) - 1 < workDim (n + 1)) :
    let c : WorkIdx (n + 1) := ⟨((1 <<< k.val) ^^^ (r.val + 1)) - 1, hr_lt⟩
    ∀ j : WorkIdx (n + 1), j ≠ c → M r j = 0 := by
  intro c j hjc
  by_cases h0 : M r j = 0
  · exact h0
  · exfalso; apply hjc; apply Fin.ext; dsimp only [c]
    have hc := hsupport r j h0
    have h1 := (nat_xor_cancel_left (1 <<< k.val) (j.val + 1)).symm.trans (congrArg ((1 <<< k.val) ^^^ ·) hc)
    omega

private theorem slTwistCochain_val_one_or_neg_one (n : Nat) (x y : CubeIdx n) :
    slTwistCochain n x y = 1 ∨ slTwistCochain n x y = -1 := by
  rw [slTwistCochain_mod8]; dsimp only
  split
  · exact Or.inr rfl
  · exact Or.inl rfl

private theorem compressedL_entry_symm_or_skew (n : Nat) (a : Fin n) (i j : WorkIdx n) :
    compressedL (slTwistCochain n) a j i = compressedL (slTwistCochain n) a i j ∨
    compressedL (slTwistCochain n) a j i = - compressedL (slTwistCochain n) a i j := by
  dsimp only [compressedL, basisCubeIdx, workToCubeIdx]
  by_cases h1 : ((1 <<< a.val) ^^^ (j.val + 1)) = i.val + 1
  · have h2 : ((1 <<< a.val) ^^^ (i.val + 1)) = j.val + 1 := by
      have h0 := congrArg ((1 <<< a.val) ^^^ ·) h1
      rw [← Nat.xor_assoc, Nat.xor_self, Nat.zero_xor] at h0; exact h0.symm
    rw [ite_eq_left h1, ite_eq_left h2]
    rcases slTwistCochain_val_one_or_neg_one n _ _ with hji | hji <;>
    rcases slTwistCochain_val_one_or_neg_one n _ _ with hij | hij <;>
    rw [hji, hij] <;> omega
  · have h2 : ((1 <<< a.val) ^^^ (i.val + 1)) ≠ j.val + 1 := by
      intro h; apply h1
      have h0 := congrArg ((1 <<< a.val) ^^^ ·) h
      rw [← Nat.xor_assoc, Nat.xor_self, Nat.zero_xor] at h0; exact h0.symm
    rw [ite_eq_right h1, ite_eq_right h2]; exact Or.inl rfl

private theorem compressedR_entry_symm_or_skew (n : Nat) (b : Fin n) (i j : WorkIdx n) :
    compressedR (slTwistCochain n) b j i = compressedR (slTwistCochain n) b i j ∨
    compressedR (slTwistCochain n) b j i = - compressedR (slTwistCochain n) b i j := by
  dsimp only [compressedR, basisCubeIdx, workToCubeIdx]
  by_cases h1 : ((j.val + 1) ^^^ (1 <<< b.val)) = i.val + 1
  · have h2 : ((i.val + 1) ^^^ (1 <<< b.val)) = j.val + 1 := by
      have h0 := congrArg (· ^^^ (1 <<< b.val)) h1
      rw [Nat.xor_assoc, Nat.xor_self, Nat.xor_zero] at h0; exact h0.symm
    rw [ite_eq_left h1, ite_eq_left h2]
    rcases slTwistCochain_val_one_or_neg_one n _ _ with hji | hji <;>
    rcases slTwistCochain_val_one_or_neg_one n _ _ with hij | hij <;>
    rw [hji, hij] <;> omega
  · have h2 : ((i.val + 1) ^^^ (1 <<< b.val)) ≠ j.val + 1 := by
      intro h; apply h1
      have h0 := congrArg (· ^^^ (1 <<< b.val)) h
      rw [Nat.xor_assoc, Nat.xor_self, Nat.xor_zero] at h0; exact h0.symm
    rw [ite_eq_right h1, ite_eq_right h2]; exact Or.inl rfl

-- === [RANKJUMP-BLOCK 26-2-5 START: Коммутатор [elemDiag, elemSkew] и диагонали нижнего экватора] ===

private theorem matComm_elemDiag_elemSkew_self {m : Nat} (p q : Fin m) (hpq : p ≠ q) :
    matComm (elemDiag p q) (elemSkew p q) = matSmul 2 (elemSym p q) := by
  dsimp only [matComm, elemDiag, elemSkew]
  rw [matMul_sub_left (elemE p p) (elemE q q) (matSub (elemE p q) (elemE q p)),
      matMul_sub_right (elemE p p) (elemE p q) (elemE q p),
      matMul_sub_right (elemE q q) (elemE p q) (elemE q p),
      matMul_sub_left (elemE p q) (elemE q p) (matSub (elemE p p) (elemE q q)),
      matMul_sub_right (elemE p q) (elemE p p) (elemE q q),
      matMul_sub_right (elemE q p) (elemE p p) (elemE q q),
      matMul_elemE_eq p p q, matMul_elemE_ne p p q p hpq,
      matMul_elemE_ne q q p q hpq.symm, matMul_elemE_eq q q p,
      matMul_elemE_ne p q p p hpq.symm, matMul_elemE_eq p q q,
      matMul_elemE_eq q p p, matMul_elemE_ne q p q q hpq]
  funext i j; dsimp only [matAdd, matSub, matSmul, elemSym]; omega

private theorem eqLow_elemDiag_of_lowerSide (n : Nat) (hn : 4 ≤ n)
    (hlow : ∀ u v : WorkIdx n, DyadicSkewReach (CompressedGen (slTwistCochain (n + 1))) (embedLower u) (embedLower v))
    (i : WorkIdx (n + 1)) (hside : isLowerSide n i = true) :
    DyadicLieSpan (CompressedGen (slTwistCochain (n + 1))) (elemDiag (eqLowIdx n (by omega)) i) := by
  have hsk := eqLow_span_of_lowerSide n hn hlow i hside
  let ulow : WorkIdx n := ⟨2 ^ n - 3, by have := sixteen_le_two_pow hn; dsimp only [workDim]; omega⟩
  have hbr := build_eq_low_bridge_succ n hn hlow
  dsimp only [DyadicSkewReach] at hbr
  let w : WorkIdx n := ⟨0, by have := sixteen_le_two_pow hn; dsimp only [workDim]; omega⟩
  have hne_uw : ulow ≠ w := by intro h; have := congrArg Fin.val h; have := sixteen_le_two_pow hn; dsimp only [ulow, w] at *; omega
  have hHw := lower_elemDiag_of_hlow n hn hlow ulow w hne_uw
  have hne_eu : eqLowIdx n (by omega) ≠ embedLower ulow := by
    intro h; have := congrArg Fin.val h; have := sixteen_le_two_pow hn; dsimp only [eqLowIdx, embedLower, ulow] at *; omega
  have hne_ew : eqLowIdx n (by omega) ≠ embedLower w := by
    intro h; have := congrArg Fin.val h; have := sixteen_le_two_pow hn; dsimp only [eqLowIdx, embedLower, w] at *; omega
  have hsym_eu : DyadicLieSpan (CompressedGen (slTwistCochain (n + 1))) (elemSym (eqLowIdx n (by omega)) (embedLower ulow)) := by
    have hc := DyadicLieSpan.comm hHw (DyadicLieSpan.smul (-1) hbr)
    have hflip : matSmul (-1) (elemSkew (eqLowIdx n (by omega)) (embedLower ulow)) =
        elemSkew (embedLower ulow) (eqLowIdx n (by omega)) := by funext a b; dsimp only [matSmul, elemSkew, matSub]; omega
    rw [hflip, matComm_elemDiag_elemSkew_cross (embedLower ulow) (embedLower w) (eqLowIdx n (by omega))
      (fun h => hne_uw (embedLower_inj h)) hne_eu.symm hne_ew.symm, elemSym_symm] at hc; exact hc
  have hd_eu : DyadicLieSpan (CompressedGen (slTwistCochain (n + 1))) (elemDiag (eqLowIdx n (by omega)) (embedLower ulow)) := by
    have hc := DyadicLieSpan.smul (-1) (DyadicLieSpan.comm hsym_eu hbr)
    rw [comm_elemSym_elemSkew_diag (eqLowIdx n (by omega)) (embedLower ulow) hne_eu] at hc
    have hpos : matSmul (-1) (matSmul (-2) (elemDiag (eqLowIdx n (by omega)) (embedLower ulow))) =
        matSmul 2 (elemDiag (eqLowIdx n (by omega)) (embedLower ulow)) := by funext a b; dsimp only [matSmul]; omega
    rw [hpos] at hc; exact DyadicLieSpan.div2 hc
  by_cases hiel : i = eqLowIdx n (by omega)
  · have hz : elemDiag (eqLowIdx n (by omega)) i = matSmul 0 (elemDiag (eqLowIdx n (by omega)) (embedLower ulow)) := by
      rw [hiel]; funext a b; dsimp only [elemDiag, matSub, matSmul]; omega
    rw [hz]; exact DyadicLieSpan.smul 0 hd_eu
  · have hsym_ei : DyadicLieSpan (CompressedGen (slTwistCochain (n + 1))) (elemSym (eqLowIdx n (by omega)) i) := by
      by_cases hiu : i = embedLower ulow
      · rw [hiu]; exact hsym_eu
      · have hc := DyadicLieSpan.comm hd_eu hsk
        rwa [matComm_elemDiag_elemSkew_cross (eqLowIdx n (by omega)) (embedLower ulow) i hne_eu (Ne.symm hiel) (Ne.symm hiu)] at hc
    have hd2 := DyadicLieSpan.smul (-1) (DyadicLieSpan.comm hsym_ei hsk)
    rw [comm_elemSym_elemSkew_diag (eqLowIdx n (by omega)) i (Ne.symm hiel)] at hd2
    have hpos : matSmul (-1) (matSmul (-2) (elemDiag (eqLowIdx n (by omega)) i)) =
        matSmul 2 (elemDiag (eqLowIdx n (by omega)) i) := by funext a b; dsimp only [matSmul]; omega
    rw [hpos] at hd2; exact DyadicLieSpan.div2 hd2

-- === [RANKJUMP-BLOCK 26-2-6 START: Диагонали и симметрические элементы верхнего экватора] ===

private theorem eqHigh_elemDiag_of_upperSide (n : Nat) (hn : 4 ≤ n)
    (hlow : ∀ u v : WorkIdx n, DyadicSkewReach (CompressedGen (slTwistCochain (n + 1))) (embedLower u) (embedLower v))
    (hup : ∀ u v : WorkIdx n, DyadicSkewReach (CompressedGen (slTwistCochain (n + 1))) (embedUpper u) (embedUpper v))
    (i : WorkIdx (n + 1)) (hside : isLowerSide n i = false) :
    DyadicLieSpan (CompressedGen (slTwistCochain (n + 1))) (elemDiag (eqHighIdx n (by omega)) i) := by
  have hsk := eqHigh_span_of_upperSide n hn hlow hup i hside
  let uhigh : WorkIdx n := ⟨0, by have := sixteen_le_two_pow hn; dsimp only [workDim]; omega⟩
  have hbr := build_eq_high_bridge_succ n hn hlow hup
  dsimp only [DyadicSkewReach] at hbr
  let w : WorkIdx n := ⟨1, by have := sixteen_le_two_pow hn; dsimp only [workDim]; omega⟩
  have hne_uw : uhigh ≠ w := by intro h; have := congrArg Fin.val h; dsimp only [uhigh, w] at *; omega
  have hHw := upper_elemDiag_of_hlow_hup n hn hlow hup uhigh w
  have hne_eu : eqHighIdx n (by omega) ≠ embedUpper uhigh := by
    intro h; have := congrArg Fin.val h; have := sixteen_le_two_pow hn; dsimp only [eqHighIdx, embedUpper, uhigh] at *; omega
  have hne_ew : eqHighIdx n (by omega) ≠ embedUpper w := by
    intro h; have := congrArg Fin.val h; have := sixteen_le_two_pow hn; dsimp only [eqHighIdx, embedUpper, w] at *; omega
  have hsym_eu : DyadicLieSpan (CompressedGen (slTwistCochain (n + 1))) (elemSym (eqHighIdx n (by omega)) (embedUpper uhigh)) := by
    have hc := DyadicLieSpan.comm hHw (DyadicLieSpan.smul (-1) hbr)
    have hflip : matSmul (-1) (elemSkew (eqHighIdx n (by omega)) (embedUpper uhigh)) =
        elemSkew (embedUpper uhigh) (eqHighIdx n (by omega)) := by funext a b; dsimp only [matSmul, elemSkew, matSub]; omega
    rw [hflip, matComm_elemDiag_elemSkew_cross (embedUpper uhigh) (embedUpper w) (eqHighIdx n (by omega))
      (fun h => hne_uw (embedUpper_inj h)) hne_eu.symm hne_ew.symm, elemSym_symm] at hc; exact hc
  have hd_eu : DyadicLieSpan (CompressedGen (slTwistCochain (n + 1))) (elemDiag (eqHighIdx n (by omega)) (embedUpper uhigh)) := by
    have hc := DyadicLieSpan.smul (-1) (DyadicLieSpan.comm hsym_eu hbr)
    rw [comm_elemSym_elemSkew_diag (eqHighIdx n (by omega)) (embedUpper uhigh) hne_eu] at hc
    have hpos : matSmul (-1) (matSmul (-2) (elemDiag (eqHighIdx n (by omega)) (embedUpper uhigh))) =
        matSmul 2 (elemDiag (eqHighIdx n (by omega)) (embedUpper uhigh)) := by funext a b; dsimp only [matSmul]; omega
    rw [hpos] at hc; exact DyadicLieSpan.div2 hc
  by_cases hieh : i = eqHighIdx n (by omega)
  · have hz : elemDiag (eqHighIdx n (by omega)) i = matSmul 0 (elemDiag (eqHighIdx n (by omega)) (embedUpper uhigh)) := by
      rw [hieh]; funext a b; dsimp only [elemDiag, matSub, matSmul]; omega
    rw [hz]; exact DyadicLieSpan.smul 0 hd_eu
  · have hsym_ei : DyadicLieSpan (CompressedGen (slTwistCochain (n + 1))) (elemSym (eqHighIdx n (by omega)) i) := by
      by_cases hiu : i = embedUpper uhigh
      · rw [hiu]; exact hsym_eu
      · have hc := DyadicLieSpan.comm hd_eu hsk
        rwa [matComm_elemDiag_elemSkew_cross (eqHighIdx n (by omega)) (embedUpper uhigh) i hne_eu (Ne.symm hieh) (Ne.symm hiu)] at hc
    have hd2 := DyadicLieSpan.smul (-1) (DyadicLieSpan.comm hsym_ei hsk)
    rw [comm_elemSym_elemSkew_diag (eqHighIdx n (by omega)) i (Ne.symm hieh)] at hd2
    have hpos : matSmul (-1) (matSmul (-2) (elemDiag (eqHighIdx n (by omega)) i)) =
        matSmul 2 (elemDiag (eqHighIdx n (by omega)) i) := by funext a b; dsimp only [matSmul]; omega
    rw [hpos] at hd2; exact DyadicLieSpan.div2 hd2

private theorem eq_skew_and_sym_of_same_side (n : Nat) (hn : 4 ≤ n)
    (hlow : ∀ u v : WorkIdx n, DyadicSkewReach (CompressedGen (slTwistCochain (n + 1))) (embedLower u) (embedLower v))
    (hup : ∀ u v : WorkIdx n, DyadicSkewReach (CompressedGen (slTwistCochain (n + 1))) (embedUpper u) (embedUpper v))
    {r c : WorkIdx (n + 1)} (hr : isEqIdx n hn r = true) (hrc : r ≠ c)
    (hside : isLowerSide n c = isLowerSide n r) :
    DyadicLieSpan (CompressedGen (slTwistCochain (n + 1))) (elemSkew r c) ∧
    DyadicLieSpan (CompressedGen (slTwistCochain (n + 1))) (elemSym r c) := by
  dsimp only [isEqIdx] at hr
  rcases of_decide_eq_true hr with h | h
  · rw [h] at hside hrc ⊢
    have hsl : isLowerSide n (eqLowIdx n (by omega)) = true := by
      have hp := sixteen_le_two_pow hn; dsimp only [isLowerSide, eqLowIdx]
      have hlt : 2 ^ n - 2 + 1 < 2 ^ n := by omega
      simp only [hlt, decide_true]
    rw [hsl] at hside
    have hsk := eqLow_span_of_lowerSide n hn hlow c hside
    have hd := eqLow_elemDiag_of_lowerSide n hn hlow c hside
    have hsym := DyadicLieSpan.comm hd hsk
    rw [matComm_elemDiag_elemSkew_self (eqLowIdx n (by omega)) c hrc] at hsym
    exact ⟨hsk, DyadicLieSpan.div2 hsym⟩
  · rw [h] at hside hrc ⊢
    have hsu : isLowerSide n (eqHighIdx n (by omega)) = false := by
      have hp := sixteen_le_two_pow hn; dsimp only [isLowerSide, eqHighIdx]
      have hge : ¬(2 ^ n - 1 + 1 < 2 ^ n) := by omega
      simp only [hge, decide_false]
    rw [hsu] at hside
    have hsk := eqHigh_span_of_upperSide n hn hlow hup c hside
    have hd := eqHigh_elemDiag_of_upperSide n hn hlow hup c hside
    have hsym := DyadicLieSpan.comm hd hsk
    rw [matComm_elemDiag_elemSkew_self (eqHighIdx n (by omega)) c hrc] at hsym
    exact ⟨hsk, DyadicLieSpan.div2 hsym⟩

-- === [RANKJUMP-BLOCK 26-2-7-1 START: Однострочный экваториальный вычет eqCrossTerm] ===

private def eqCrossTerm {m : Nat} (M : Fin m → Fin m → Int) (r c : Fin m) : Fin m → Fin m → Int :=
  fun i j => if i = r ∧ j = c then M r c else if i = c ∧ j = r then M c r else 0

private theorem eqCrossTerm_mem_span (n : Nat) (hn : 4 ≤ n)
    (hlow : ∀ u v : WorkIdx n, DyadicSkewReach (CompressedGen (slTwistCochain (n + 1))) (embedLower u) (embedLower v))
    (hup : ∀ u v : WorkIdx n, DyadicSkewReach (CompressedGen (slTwistCochain (n + 1))) (embedUpper u) (embedUpper v))
    (M : WorkIdx (n + 1) → WorkIdx (n + 1) → Int)
    {r c : WorkIdx (n + 1)} (hr : isEqIdx n hn r = true) (hrc : r ≠ c)
    (hside : isLowerSide n c = isLowerSide n r)
    (hsym_or_skew : M c r = M r c ∨ M c r = - M r c) :
    DyadicLieSpan (CompressedGen (slTwistCochain (n + 1))) (eqCrossTerm M r c) := by
  obtain ⟨hsk, hsym⟩ := eq_skew_and_sym_of_same_side n hn hlow hup hr hrc hside
  rcases hsym_or_skew with hpos | hneg
  · have heq : eqCrossTerm M r c = matSmul (M r c) (elemSym r c) := by
      funext i j; dsimp only [eqCrossTerm, matSmul, elemSym, matAdd, elemE]
      by_cases h1 : i = r ∧ j = c
      · have h2 : ¬(i = c ∧ j = r) := fun h => hrc (h1.1.symm.trans h.1)
        rw [ite_eq_left h1, ite_eq_right h2, ite_eq_left' h1 (1 : Int) 0]; omega
      · by_cases h2 : i = c ∧ j = r
        · rw [ite_eq_right h1, ite_eq_left h2, ite_eq_right' h1 (1 : Int) 0, ite_eq_left' h2 (1 : Int) 0]; omega
        · rw [ite_eq_right h1, ite_eq_right h2, ite_eq_right' h1 (1 : Int) 0, ite_eq_right' h2 (1 : Int) 0]; omega
    rw [heq]; exact DyadicLieSpan.smul (M r c) hsym
  · have heq : eqCrossTerm M r c = matSmul (M r c) (elemSkew r c) := by
      funext i j; dsimp only [eqCrossTerm, matSmul, elemSkew, matSub, elemE]
      by_cases h1 : i = r ∧ j = c
      · have h2 : ¬(i = c ∧ j = r) := fun h => hrc (h1.1.symm.trans h.1)
        rw [ite_eq_left h1, ite_eq_right h2, ite_eq_left' h1 (1 : Int) 0]; omega
      · by_cases h2 : i = c ∧ j = r
        · rw [ite_eq_right h1, ite_eq_left h2, ite_eq_right' h1 (1 : Int) 0, ite_eq_left' h2 (1 : Int) 0]; omega
        · rw [ite_eq_right h1, ite_eq_right h2, ite_eq_right' h1 (1 : Int) 0, ite_eq_right' h2 (1 : Int) 0]; omega
    rw [heq]; exact DyadicLieSpan.smul (M r c) hsk

-- === [RANKJUMP-BLOCK 26-2-7-2 START: Обнуление строки и столбца вычитанием eqCrossTerm] ===

private theorem sub_eqCrossTerm_eq {m : Nat} (M : Fin m → Fin m → Int)
    (hsym_or_skew : ∀ i j : Fin m, M j i = M i j ∨ M j i = - M i j)
    {r c : Fin m} (hrr : M r r = 0) (hcol : ∀ j : Fin m, j ≠ c → M r j = 0) (i j : Fin m) :
    matSub M (eqCrossTerm M r c) i j = if i = r ∨ j = r then 0 else M i j := by
  have hrow0 : ∀ x : Fin m, x ≠ c → M x r = 0 := by
    intro x hxc; rcases hsym_or_skew r x with h1 | h2
    · rw [h1, hcol x hxc]
    · rw [h2, hcol x hxc]; rfl
  dsimp only [matSub, eqCrossTerm]
  by_cases hir : i = r
  · rw [ite_eq_left (Or.inl hir), hir]
    by_cases hjc : j = c
    · rw [hjc, ite_eq_left ⟨rfl, rfl⟩]; omega
    · rw [ite_eq_right (fun h : r = r ∧ j = c => hjc h.2)]
      by_cases hjr : j = r
      · rw [hjr, ite_eq_right (fun h : r = c ∧ r = r => hjc (hjr.trans h.1)), hrr]; omega
      · rw [ite_eq_right (fun h : r = c ∧ j = r => hjr h.2), hcol j hjc]; omega
  · by_cases hjr : j = r
    · rw [ite_eq_left (Or.inr hjr), hjr]
      by_cases hic : i = c
      · rw [hic, ite_eq_right (fun h : c = r ∧ r = c => hir (hic.trans h.1)), ite_eq_left ⟨rfl, rfl⟩]; omega
      · rw [ite_eq_right (fun h : i = r ∧ r = c => hir h.1),
            ite_eq_right (fun h : i = c ∧ r = r => hic h.1), hrow0 i hic]; omega
    · have h1 : ¬(i = r ∧ j = c) := fun h => hir h.1
      have h2 : ¬(i = c ∧ j = r) := fun h => hjr h.2
      have h12 : ¬(i = r ∨ j = r) := fun h => h.elim hir hjr
      rw [ite_eq_right h1, ite_eq_right h2, ite_eq_right h12]; omega

-- === [RANKJUMP-BLOCK 26-2-7-3A-1 START: Границы образа экваториальной строки при XOR-сдвиге] ===

private theorem eq_row_xor_bounds (n : Nat) (hn : 4 ≤ n) (k : Fin n)
    {r : WorkIdx (n + 1)} (hr : isEqIdx n hn r = true) :
    ((1 <<< k.val) ^^^ (r.val + 1)) ≠ 0 ∧
    ((1 <<< k.val) ^^^ (r.val + 1)) - 1 < 2 ^ (n + 1) - 2 := by
  have hp16 : 16 ≤ 2 ^ n := sixteen_le_two_pow hn
  have h2n : 2 ^ (n + 1) = 2 ^ n + 2 ^ n := by rw [Nat.pow_succ, Nat.mul_two]
  have hshift : 1 <<< k.val < 2 ^ n := by
    rw [Nat.shiftLeft_eq, Nat.one_mul]; exact Nat.pow_lt_pow_right (by decide : 1 < 2) k.isLt
  have hk_le : 2 ^ k.val ≤ 2 ^ (n - 1) :=
    Nat.pow_le_pow_right (by decide : 1 ≤ 2) (by have := k.isLt; omega)
  have hn_split : 2 ^ n = 2 ^ (n - 1) + 2 ^ (n - 1) := by
    have hn_eq : n = (n - 1) + 1 := by omega
    have hp_eq : 2 ^ n = 2 ^ ((n - 1) + 1) := congrArg (2 ^ ·) hn_eq
    rw [hp_eq, Nat.pow_succ, Nat.mul_two]
  have hr_range : 2 ^ n - 1 ≤ r.val + 1 ∧ r.val + 1 ≤ 2 ^ n := by
    dsimp only [isEqIdx] at hr
    rcases of_decide_eq_true hr with h | h <;> have hv := congrArg Fin.val h <;>
      dsimp only [eqLowIdx, eqHighIdx] at hv <;> omega
  refine ⟨?_, ?_⟩
  · intro hz
    have h1 := (nat_xor_cancel_left (1 <<< k.val) (r.val + 1)).symm.trans (congrArg ((1 <<< k.val) ^^^ ·) hz)
    rw [Nat.xor_zero, Nat.shiftLeft_eq, Nat.one_mul] at h1
    have _ := hp16; have _ := h1; have _ := hk_le; have _ := hn_split; have _ := hr_range
    omega
  · have hx_bound : ((1 <<< k.val) ^^^ (r.val + 1)) < 2 ^ n + 2 ^ n - 1 := by
      by_cases hlt : r.val + 1 < 2 ^ n
      · have hlt_n := nat_xor_lt_two_pow_of_lt hshift hlt
        have _ := hp16; have _ := hlt_n
        omega
      · have heq : r.val + 1 = 2 ^ n := by have _ := hr_range; omega
        have hxor_eq : ((1 <<< k.val) ^^^ (r.val + 1)) = 2 ^ k.val + 2 ^ n := by
          rw [heq, Nat.xor_comm, xor_two_pow_of_lt hshift, Nat.shiftLeft_eq, Nat.one_mul]
        have _ := hp16; have _ := hk_le; have _ := hn_split; have _ := hxor_eq
        omega
    rw [h2n]
    have _ := hp16; have _ := hx_bound
    omega

-- === [RANKJUMP-BLOCK 26-2-7-3A-2 START: Существование и принадлежность eqCrossTerm для экваториальной строки] ===

private theorem eq_row_crossTerm_mem_span (n : Nat) (hn : 4 ≤ n)
    (hlow : ∀ u v : WorkIdx n, DyadicSkewReach (CompressedGen (slTwistCochain (n + 1))) (embedLower u) (embedLower v))
    (hup : ∀ u v : WorkIdx n, DyadicSkewReach (CompressedGen (slTwistCochain (n + 1))) (embedUpper u) (embedUpper v))
    (k : Fin n) (M : WorkIdx (n + 1) → WorkIdx (n + 1) → Int)
    (hsym_or_skew : ∀ i j : WorkIdx (n + 1), M j i = M i j ∨ M j i = - M i j)
    (hsupport : ∀ i j : WorkIdx (n + 1), M i j ≠ 0 → ((1 <<< k.val) ^^^ (j.val + 1)) = i.val + 1)
    (hblock : ∀ i j : WorkIdx (n + 1), isLowerSide n i ≠ isLowerSide n j → M i j = 0)
    {r : WorkIdx (n + 1)} (hr : isEqIdx n hn r = true) :
    ∃ c : WorkIdx (n + 1), (∀ j : WorkIdx (n + 1), j ≠ c → M r j = 0) ∧
      DyadicLieSpan (CompressedGen (slTwistCochain (n + 1))) (eqCrossTerm M r c) := by
  obtain ⟨hx_ne, hx_lt⟩ := eq_row_xor_bounds n hn k hr
  let c : WorkIdx (n + 1) := ⟨((1 <<< k.val) ^^^ (r.val + 1)) - 1, hx_lt⟩
  refine ⟨c, axis_shift_unique_col k M hsupport r hx_lt, ?_⟩
  by_cases hrc : r = c
  · have hrc_val := congrArg Fin.val hrc
    dsimp only [c] at hrc_val
    have hx_eq : ((1 <<< k.val) ^^^ (r.val + 1)) = r.val + 1 := by
      have _ := hx_ne; omega
    exact absurd hx_eq (shiftLeft_xor_ne_self k.val (r.val + 1))
  · by_cases hz : M r c = 0
    · have hp16 : 16 ≤ 2 ^ n := sixteen_le_two_pow hn
      have hbr := build_eq_low_bridge_succ n hn hlow
      dsimp only [DyadicSkewReach] at hbr
      have hzero : eqCrossTerm M r c =
          matSmul 0 (elemSkew (eqLowIdx n (by omega)) (embedLower ⟨2 ^ n - 3, by show 2 ^ n - 3 < 2 ^ n - 2; have _ := hp16; omega⟩)) := by
        funext i j; dsimp only [eqCrossTerm, matSmul]
        by_cases h1 : i = r ∧ j = c
        · rw [ite_eq_left h1, hz]; omega
        · by_cases h2 : i = c ∧ j = r
          · rw [ite_eq_right h1, ite_eq_left h2]
            rcases hsym_or_skew r c with hpos | hneg
            · rw [hpos, hz]; omega
            · rw [hneg, hz]; omega
          · rw [ite_eq_right h1, ite_eq_right h2]; omega
      rw [hzero]; exact DyadicLieSpan.smul 0 hbr
    · by_cases hside : isLowerSide n c = isLowerSide n r
      · exact eqCrossTerm_mem_span n hn hlow hup M hr hrc hside (hsym_or_skew r c)
      · exact absurd (hblock r c (Ne.symm hside)) hz

-- === [RANKJUMP-BLOCK 26-2-7-3B-1 START: Одношаговый экваториальный вычет и сохранение инвариантов оси] ===

private theorem sub_eqCrossTerm_mem_span (n : Nat) (hn : 4 ≤ n)
    (hlow : ∀ u v : WorkIdx n, DyadicSkewReach (CompressedGen (slTwistCochain (n + 1))) (embedLower u) (embedLower v))
    (hup : ∀ u v : WorkIdx n, DyadicSkewReach (CompressedGen (slTwistCochain (n + 1))) (embedUpper u) (embedUpper v))
    (k : Fin n) (M : WorkIdx (n + 1) → WorkIdx (n + 1) → Int)
    (hM_span : DyadicLieSpan (CompressedGen (slTwistCochain (n + 1))) M)
    (hdiag : ∀ i : WorkIdx (n + 1), M i i = 0)
    (hsym_or_skew : ∀ i j : WorkIdx (n + 1), M j i = M i j ∨ M j i = - M i j)
    (hsupport : ∀ i j : WorkIdx (n + 1), M i j ≠ 0 → ((1 <<< k.val) ^^^ (j.val + 1)) = i.val + 1)
    (hblock : ∀ i j : WorkIdx (n + 1), isLowerSide n i ≠ isLowerSide n j → M i j = 0)
    {r : WorkIdx (n + 1)} (hr : isEqIdx n hn r = true) :
    ∃ M' : WorkIdx (n + 1) → WorkIdx (n + 1) → Int,
      DyadicLieSpan (CompressedGen (slTwistCochain (n + 1))) M' ∧
      (∀ i j : WorkIdx (n + 1), M' i j = if i = r ∨ j = r then 0 else M i j) ∧
      (∀ i : WorkIdx (n + 1), M' i i = 0) ∧
      (∀ i j : WorkIdx (n + 1), M' j i = M' i j ∨ M' j i = - M' i j) ∧
      (∀ i j : WorkIdx (n + 1), M' i j ≠ 0 → ((1 <<< k.val) ^^^ (j.val + 1)) = i.val + 1) ∧
      (∀ i j : WorkIdx (n + 1), isLowerSide n i ≠ isLowerSide n j → M' i j = 0) := by
  obtain ⟨c, hcol, hspan_c⟩ := eq_row_crossTerm_mem_span n hn hlow hup k M hsym_or_skew hsupport hblock hr
  let M' : WorkIdx (n + 1) → WorkIdx (n + 1) → Int := matSub M (eqCrossTerm M r c)
  have hsub_add : M' = matAdd M (matSmul (-1) (eqCrossTerm M r c)) := by
    funext i j; dsimp only [M', matSub, matAdd, matSmul]; omega
  have hM'_span : DyadicLieSpan (CompressedGen (slTwistCochain (n + 1))) M' := by
    rw [hsub_add]; exact DyadicLieSpan.add hM_span (DyadicLieSpan.smul (-1) hspan_c)
  have hM'_entry : ∀ i j : WorkIdx (n + 1), M' i j = if i = r ∨ j = r then 0 else M i j :=
    fun i j => sub_eqCrossTerm_eq M hsym_or_skew (hdiag r) hcol i j
  refine ⟨M', hM'_span, hM'_entry, fun i => ?_, fun i j => ?_, fun i j hne => ?_, fun i j hs => ?_⟩
  · rw [hM'_entry]; by_cases h : i = r ∨ i = r
    · rw [ite_eq_left h]
    · rw [ite_eq_right h]; exact hdiag i
  · rw [hM'_entry j i, hM'_entry i j]
    by_cases h : i = r ∨ j = r
    · rw [ite_eq_left (h.elim Or.inr Or.inl), ite_eq_left h]; exact Or.inl rfl
    · rw [ite_eq_right (fun hc : j = r ∨ i = r => h (hc.elim Or.inr Or.inl)), ite_eq_right h]; exact hsym_or_skew i j
  · rw [hM'_entry] at hne
    by_cases h : i = r ∨ j = r
    · rw [ite_eq_left h] at hne; exact absurd rfl hne
    · rw [ite_eq_right h] at hne; exact hsupport i j hne
  · rw [hM'_entry]; by_cases h : i = r ∨ j = r
    · rw [ite_eq_left h]
    · rw [ite_eq_right h]; exact hblock i j hs

-- === [RANKJUMP-BLOCK 27-1A START: Общая формула замкнутости подкуба {1 .. 2^m - 1} по XOR] ===

private theorem xor_lt_two_pow_of_shift_lt {a m x : Nat} (ha : a < m) (hx : x < 2 ^ m) :
    ((1 <<< a) ^^^ x) < 2 ^ m :=
  Nat.xor_lt_two_pow (one_shiftLeft_lt_two_pow ha) hx

private theorem lt_two_pow_of_xor_lt_two_pow {a m x : Nat} (ha : a < m)
    (hxor : ((1 <<< a) ^^^ x) < 2 ^ m) :
    x < 2 ^ m := by
  have hinv : (1 <<< a) ^^^ ((1 <<< a) ^^^ x) = x := nat_xor_cancel_left (1 <<< a) x
  have hlt := Nat.xor_lt_two_pow (one_shiftLeft_lt_two_pow ha) hxor
  rwa [hinv] at hlt

-- === [RANKJUMP-BLOCK 27-1B START: Блочная изоляция осевых генераторов на подкубе K_m] ===

private theorem axis_shift_subcube_off_diag_zero {n m k : Nat} (hk : k < m)
    (M : WorkIdx n → WorkIdx n → Int)
    (hsupport : ∀ i j : WorkIdx n, M i j ≠ 0 → ((1 <<< k) ^^^ (j.val + 1)) = i.val + 1)
    (i j : WorkIdx n) (hsep : (i.val < 2 ^ m - 1) ≠ (j.val < 2 ^ m - 1)) :
    M i j = 0 := by
  by_cases hne : M i j = 0
  · exact hne
  · exfalso
    have hEq : ((1 <<< k) ^^^ (j.val + 1)) = i.val + 1 := hsupport i j hne
    have hpow : 1 ≤ 2 ^ m := Nat.one_le_two_pow
    by_cases hi : i.val < 2 ^ m - 1
    · have hi_lt : ((1 <<< k) ^^^ (j.val + 1)) < 2 ^ m := by
        have _ := hpow; omega
      have hj_lt : j.val + 1 < 2 ^ m := lt_two_pow_of_xor_lt_two_pow hk hi_lt
      have hj : j.val < 2 ^ m - 1 := by have _ := hpow; omega
      exact hsep (propext ⟨fun _ => hj, fun _ => hi⟩)
    · have hj : j.val < 2 ^ m - 1 := by
        by_cases hj' : j.val < 2 ^ m - 1
        · exact hj'
        · exact absurd (propext ⟨fun h => absurd h hi, fun h => absurd h hj'⟩) hsep
      have hj_lt : j.val + 1 < 2 ^ m := by have _ := hpow; omega
      have hi_lt : ((1 <<< k) ^^^ (j.val + 1)) < 2 ^ m := xor_lt_two_pow_of_shift_lt hk hj_lt
      exact hi (by have _ := hpow; omega)

-- === [RANKJUMP-BLOCK 27-1C START: Ограничение блочно-изолированных матриц на начальный блок Fin d] ===

private def restrictTopLeft {n d : Nat} (hd : d ≤ workDim n) (M : Mat (workDim n)) : Mat d :=
  fun i j => M ⟨i.val, Nat.lt_of_lt_of_le i.isLt hd⟩ ⟨j.val, Nat.lt_of_lt_of_le j.isLt hd⟩

private def extendTopLeft {n : Nat} (d : Nat) (A : Mat d) : Mat (workDim n) :=
  fun i j =>
    if hi : i.val < d then
      if hj : j.val < d then A ⟨i.val, hi⟩ ⟨j.val, hj⟩ else 0
    else 0

private def IsTopLeftBlock {n : Nat} (d : Nat) (M : Mat (workDim n)) : Prop :=
  ∀ i j : WorkIdx n, (i.val < d) ≠ (j.val < d) → M i j = 0

private theorem restrictTopLeft_add {n d : Nat} (hd : d ≤ workDim n) (A B : Mat (workDim n)) :
    restrictTopLeft hd (matAdd A B) = matAdd (restrictTopLeft hd A) (restrictTopLeft hd B) := rfl

private theorem restrictTopLeft_smul {n d : Nat} (hd : d ≤ workDim n) (c : Int) (A : Mat (workDim n)) :
    restrictTopLeft hd (matSmul c A) = matSmul c (restrictTopLeft hd A) := rfl

private theorem extendTopLeft_restrictTopLeft_of_outer_zero {n d : Nat} (hd : d ≤ workDim n)
    (M : Mat (workDim n)) (hblk : IsTopLeftBlock d M)
    (houter : ∀ i j : WorkIdx n, ¬(i.val < d) → ¬(j.val < d) → M i j = 0) :
    extendTopLeft d (restrictTopLeft hd M) = M := by
  funext i j; dsimp only [extendTopLeft, restrictTopLeft]
  by_cases hi : i.val < d
  · rw [dite_eq_left hi]
    by_cases hj : j.val < d
    · rw [dite_eq_left hj]
    · rw [dite_eq_right hj]; exact (hblk i j (fun heq => hj (heq ▸ hi))).symm
  · rw [dite_eq_right hi]
    by_cases hj : j.val < d
    · exact (hblk i j (fun heq => hi (heq ▸ hj))).symm
    · exact (houter i j hi hj).symm

-- === [RANKJUMP-BLOCK 27-1D START: Гомоморфизм умножения и скобки Ли на блок Fin d] ===

private theorem foldl_zero_tail {m d : Nat} (hd : d ≤ m) (f : Nat → Int)
    (hf : ∀ t : Nat, d ≤ t → t < m → f t = 0) :
    Fin.foldl m (fun acc (t : Fin m) => acc + f t.val) 0 =
    Fin.foldl d (fun acc (t : Fin d) => acc + f t.val) 0 := by
  induction m with
  | zero =>
    have hd0 : d = 0 := Nat.eq_zero_of_le_zero hd
    subst hd0; rfl
  | succ m ih =>
    by_cases hdm : d ≤ m
    · rw [Fin.foldl_succ_last]
      have hlast : f (Fin.last m).val = 0 := hf m hdm (Nat.lt_succ_self m)
      rw [hlast, Int.add_zero]
      exact ih hdm (fun t ht1 ht2 => hf t ht1 (Nat.lt_succ_of_lt ht2))
    · have hdeq : d = m + 1 := by omega
      subst hdeq; rfl

private theorem restrictTopLeft_mul_and_comm {n d : Nat} (hd : d ≤ workDim n)
    (A B : Mat (workDim n)) (hA : IsTopLeftBlock d A) (hB : IsTopLeftBlock d B) :
    restrictTopLeft hd (matMul A B) = matMul (restrictTopLeft hd A) (restrictTopLeft hd B) ∧
    restrictTopLeft hd (matComm A B) = matComm (restrictTopLeft hd A) (restrictTopLeft hd B) := by
  have hmul : ∀ X Y : Mat (workDim n), IsTopLeftBlock d X →
      restrictTopLeft hd (matMul X Y) = matMul (restrictTopLeft hd X) (restrictTopLeft hd Y) := by
    intro X Y hX; funext i j; dsimp only [restrictTopLeft, matMul]
    let f : Nat → Int := fun t =>
      if ht : t < workDim n then
        X ⟨i.val, Nat.lt_of_lt_of_le i.isLt hd⟩ ⟨t, ht⟩ *
        Y ⟨t, ht⟩ ⟨j.val, Nat.lt_of_lt_of_le j.isLt hd⟩
      else 0
    have h1 : Fin.foldl (workDim n) (fun acc (t : Fin (workDim n)) =>
        acc + X ⟨i.val, Nat.lt_of_lt_of_le i.isLt hd⟩ t * Y t ⟨j.val, Nat.lt_of_lt_of_le j.isLt hd⟩) 0 =
        Fin.foldl (workDim n) (fun acc (t : Fin (workDim n)) => acc + f t.val) 0 := by
      congr 1; funext acc t; dsimp only [f]; rw [dite_eq_left t.isLt]
    have h2 : Fin.foldl d (fun acc (t : Fin d) =>
        acc + X ⟨i.val, Nat.lt_of_lt_of_le i.isLt hd⟩ ⟨t.val, Nat.lt_of_lt_of_le t.isLt hd⟩ *
              Y ⟨t.val, Nat.lt_of_lt_of_le t.isLt hd⟩ ⟨j.val, Nat.lt_of_lt_of_le j.isLt hd⟩) 0 =
        Fin.foldl d (fun acc (t : Fin d) => acc + f t.val) 0 := by
      congr 1; funext acc t; dsimp only [f]; rw [dite_eq_left (Nat.lt_of_lt_of_le t.isLt hd)]
    rw [h1, h2]
    exact foldl_zero_tail hd f (fun t ht1 ht2 => by
      dsimp only [f]; rw [dite_eq_left ht2]
      have hX0 : X ⟨i.val, Nat.lt_of_lt_of_le i.isLt hd⟩ ⟨t, ht2⟩ = 0 :=
        hX ⟨i.val, Nat.lt_of_lt_of_le i.isLt hd⟩ ⟨t, ht2⟩
          (fun heq => by have ht_lt : t < d := heq ▸ i.isLt; omega)
      rw [hX0, Int.zero_mul])
  refine ⟨hmul A B hA, ?_⟩
  funext i j; dsimp only [restrictTopLeft, matComm, matSub]
  have hAB := congrFun (congrFun (hmul A B hA) i) j
  have hBA := congrFun (congrFun (hmul B A hB) i) j
  dsimp only [restrictTopLeft] at hAB hBA
  rw [hAB, hBA]

-- === [RANKJUMP-BLOCK 27-1E START: Индуктивный перенос скобок Ли с блока Fin d в DyadicLieSpan] ===

private theorem foldl_zero_all {m : Nat} (f : Nat → Int) (hf : ∀ t : Nat, t < m → f t = 0) :
    Fin.foldl m (fun acc (t : Fin m) => acc + f t.val) 0 = 0 := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [Fin.foldl_succ_last]
    have hlast : f (Fin.last m).val = 0 := hf m (Nat.lt_succ_self m)
    rw [hlast, Int.add_zero]
    exact ih (fun t ht => hf t (Nat.lt_succ_of_lt ht))

private theorem isTopLeftBlock_add {n : Nat} (d : Nat) {A B : Mat (workDim n)}
    (hA : IsTopLeftBlock d A) (hB : IsTopLeftBlock d B) : IsTopLeftBlock d (matAdd A B) := by
  intro i j hsep; dsimp only [matAdd]; rw [hA i j hsep, hB i j hsep, Int.add_zero]

private theorem isTopLeftBlock_smul {n : Nat} (d : Nat) (c : Int) {A : Mat (workDim n)}
    (hA : IsTopLeftBlock d A) : IsTopLeftBlock d (matSmul c A) := by
  intro i j hsep; dsimp only [matSmul]; rw [hA i j hsep, Int.mul_zero]

private theorem isTopLeftBlock_comm {n : Nat} (d : Nat) {A B : Mat (workDim n)}
    (hA : IsTopLeftBlock d A) (hB : IsTopLeftBlock d B) : IsTopLeftBlock d (matComm A B) := by
  have hmul : ∀ X Y : Mat (workDim n), IsTopLeftBlock d X → IsTopLeftBlock d Y →
      IsTopLeftBlock d (matMul X Y) := by
    intro X Y hX hY i j hsep; dsimp only [matMul]
    let f : Nat → Int := fun t => if ht : t < workDim n then X i ⟨t, ht⟩ * Y ⟨t, ht⟩ j else 0
    have heq : Fin.foldl (workDim n) (fun acc (t : Fin (workDim n)) => acc + X i t * Y t j) 0 =
        Fin.foldl (workDim n) (fun acc (t : Fin (workDim n)) => acc + f t.val) 0 := by
      congr 1; funext acc t; dsimp only [f]; rw [dite_eq_left t.isLt]
    rw [heq]
    exact foldl_zero_all f (fun t ht_w => by
      dsimp only [f]; rw [dite_eq_left ht_w]
      by_cases hi : i.val < d
      · have hj : ¬(j.val < d) := fun hj => hsep (propext ⟨fun _ => hj, fun _ => hi⟩)
        by_cases ht : t < d
        · rw [hY ⟨t, ht_w⟩ j (fun heq => hj (heq ▸ ht)), Int.mul_zero]
        · rw [hX i ⟨t, ht_w⟩ (fun heq => ht (heq ▸ hi)), Int.zero_mul]
      · have hj : j.val < d := by
          by_cases hj' : j.val < d
          · exact hj'
          · exact absurd (propext ⟨fun h => absurd h hi, fun h => absurd h hj'⟩) hsep
        by_cases ht : t < d
        · rw [hX i ⟨t, ht_w⟩ (fun heq => hi (heq ▸ ht)), Int.zero_mul]
        · rw [hY ⟨t, ht_w⟩ j (fun heq => ht (heq ▸ hj)), Int.mul_zero])
  intro i j hsep; dsimp only [matComm, matSub]
  rw [hmul A B hA hB i j hsep, hmul B A hB hA i j hsep, Int.sub_zero]

private inductive PureLieSpan {m : Nat} (G : Mat m → Prop) : Mat m → Prop where
  | of_gen {A : Mat m} : G A → PureLieSpan G A
  | add {A B : Mat m} : PureLieSpan G A → PureLieSpan G B → PureLieSpan G (matAdd A B)
  | smul (c : Int) {A : Mat m} : PureLieSpan G A → PureLieSpan G (matSmul c A)
  | comm {A B : Mat m} : PureLieSpan G A → PureLieSpan G B → PureLieSpan G (matComm A B)

private theorem lift_pureLieSpan_exists {n d : Nat} (hd : d ≤ workDim n)
    (G_big : Mat (workDim n) → Prop) (G_small : Mat d → Prop)
    (hgen : ∀ A : Mat d, G_small A → ∃ M : Mat (workDim n),
      G_big M ∧ IsTopLeftBlock d M ∧ restrictTopLeft hd M = A)
    {A : Mat d} (hA : PureLieSpan G_small A) :
    ∃ M : Mat (workDim n), DyadicLieSpan G_big M ∧ IsTopLeftBlock d M ∧ restrictTopLeft hd M = A := by
  induction hA with
  | of_gen hg =>
    obtain ⟨M, hM, hblk, hres⟩ := hgen _ hg
    exact ⟨M, DyadicLieSpan.of_gen hM, hblk, hres⟩
  | add _ _ ih1 ih2 =>
    obtain ⟨M1, h1, hb1, hr1⟩ := ih1; obtain ⟨M2, h2, hb2, hr2⟩ := ih2
    exact ⟨matAdd M1 M2, DyadicLieSpan.add h1 h2, isTopLeftBlock_add d hb1 hb2, by rw [restrictTopLeft_add, hr1, hr2]⟩
  | smul c _ ih =>
    obtain ⟨M, h1, hb1, hr1⟩ := ih
    exact ⟨matSmul c M, DyadicLieSpan.smul c h1, isTopLeftBlock_smul d c hb1, by rw [restrictTopLeft_smul, hr1]⟩
  | comm _ _ ih1 ih2 =>
    obtain ⟨M1, h1, hb1, hr1⟩ := ih1; obtain ⟨M2, h2, hb2, hr2⟩ := ih2
    exact ⟨matComm M1 M2, DyadicLieSpan.comm h1 h2, isTopLeftBlock_comm d hb1 hb2,
      by rw [(restrictTopLeft_mul_and_comm hd M1 M2 hb1 hb2).2, hr1, hr2]⟩

-- === [RANKJUMP-BLOCK 27-2A START: Инвариантность ограничения 4 младших генераторов на блок Fin d] ===

private theorem one_shiftLeft_lt16 {a : Nat} (ha : a < 4) : (1 <<< a) < 16 := by
  revert a; decide

private def coreL (d : Nat) (hd14 : d ≤ 14) (a : Fin 4) : Mat d :=
  fun i j =>
    if ((1 <<< a.val) ^^^ (j.val + 1)) = i.val + 1 then
      slTwistCochain 4 ⟨1 <<< a.val, one_shiftLeft_lt16 a.isLt⟩
                       ⟨j.val + 1, by have := j.isLt; omega⟩
    else 0

private def coreR (d : Nat) (hd14 : d ≤ 14) (b : Fin 4) : Mat d :=
  fun i j =>
    if ((1 <<< b.val) ^^^ (j.val + 1)) = i.val + 1 then
      slTwistCochain 4 ⟨j.val + 1, by have := j.isLt; omega⟩
                       ⟨1 <<< b.val, one_shiftLeft_lt16 b.isLt⟩
    else 0

private inductive CoreGen4 (d : Nat) (hd14 : d ≤ 14) : Mat d → Prop where
  | genL (a : Fin 4) : CoreGen4 d hd14 (coreL d hd14 a)
  | genR (b : Fin 4) : CoreGen4 d hd14 (coreR d hd14 b)

private theorem slTwistCochain_eq_four {n : Nat} (hn : 4 ≤ n) (x y : Nat) (hx : x < 16) (hy : y < 16) :
    slTwistCochain n ⟨x, Nat.lt_of_lt_of_le hx (Nat.pow_le_pow_right (by decide : 0 < 2) hn)⟩
                     ⟨y, Nat.lt_of_lt_of_le hy (Nat.pow_le_pow_right (by decide : 0 < 2) hn)⟩ =
    slTwistCochain 4 ⟨x, hx⟩ ⟨y, hy⟩ := by
  dsimp only [slTwistCochain]

private theorem restrictTopLeft_compressedL_eq_coreL {n d : Nat} (hn : 4 ≤ n)
    (hd : d ≤ workDim n) (hd14 : d ≤ 14) (a : Fin 4) :
    restrictTopLeft hd (compressedL (slTwistCochain n) ⟨a.val, Nat.lt_of_lt_of_le a.isLt hn⟩) =
    coreL d hd14 a := by
  funext i j; dsimp only [restrictTopLeft, compressedL, coreL, basisCubeIdx, workToCubeIdx]
  by_cases heq : ((1 <<< a.val) ^^^ (j.val + 1)) = i.val + 1
  · rw [ite_eq_left heq, ite_eq_left heq]
    exact slTwistCochain_eq_four hn (1 <<< a.val) (j.val + 1) (one_shiftLeft_lt16 a.isLt) (by have := j.isLt; omega)
  · rw [ite_eq_right heq, ite_eq_right heq]

-- === [RANKJUMP-BLOCK 26-2-7-3B-2 START: Двойное зануление экватора и принадлежность stripEq оболочке] ===

private theorem stripEq_mem_span_of_axis_gen (n : Nat) (hn : 4 ≤ n)
    (hlow : ∀ u v : WorkIdx n, DyadicSkewReach (CompressedGen (slTwistCochain (n + 1))) (embedLower u) (embedLower v))
    (hup : ∀ u v : WorkIdx n, DyadicSkewReach (CompressedGen (slTwistCochain (n + 1))) (embedUpper u) (embedUpper v))
    (k : Fin n) (M : WorkIdx (n + 1) → WorkIdx (n + 1) → Int)
    (hM_span : DyadicLieSpan (CompressedGen (slTwistCochain (n + 1))) M)
    (hdiag : ∀ i : WorkIdx (n + 1), M i i = 0)
    (hsym_or_skew : ∀ i j : WorkIdx (n + 1), M j i = M i j ∨ M j i = - M i j)
    (hsupport : ∀ i j : WorkIdx (n + 1), M i j ≠ 0 → ((1 <<< k.val) ^^^ (j.val + 1)) = i.val + 1)
    (hblock : ∀ i j : WorkIdx (n + 1), isLowerSide n i ≠ isLowerSide n j → M i j = 0) :
    DyadicLieSpan (CompressedGen (slTwistCochain (n + 1))) (stripEq n hn M) := by
  have hlo_is : isEqIdx n hn (eqLowIdx n (by omega)) = true := by
    dsimp only [isEqIdx]; exact decide_eq_true (Or.inl rfl)
  have hhi_is : isEqIdx n hn (eqHighIdx n (by omega)) = true := by
    dsimp only [isEqIdx]; exact decide_eq_true (Or.inr rfl)
  obtain ⟨M1, hM1_span, hM1_eq, hM1_diag, hM1_sym, hM1_supp, hM1_blk⟩ :=
    sub_eqCrossTerm_mem_span n hn hlow hup k M hM_span hdiag hsym_or_skew hsupport hblock hlo_is
  obtain ⟨M2, hM2_span, hM2_eq, _, _, _, _⟩ :=
    sub_eqCrossTerm_mem_span n hn hlow hup k M1 hM1_span hM1_diag hM1_sym hM1_supp hM1_blk hhi_is
  have heq : M2 = stripEq n hn M := by
    funext i j; rw [hM2_eq i j, hM1_eq i j]; dsimp only [stripEq]
    by_cases hor : (isEqIdx n hn i || isEqIdx n hn j) = true
    · rw [ite_eq_left hor]; dsimp only [isEqIdx] at hor
      by_cases hhi : i = eqHighIdx n (by omega) ∨ j = eqHighIdx n (by omega)
      · rw [ite_eq_left hhi]
      · rw [ite_eq_right hhi]
        have hlo : i = eqLowIdx n (by omega) ∨ j = eqLowIdx n (by omega) := by
          rcases Bool.or_eq_true_iff.mp hor with hi | hj
          · rcases of_decide_eq_true hi with h1 | h2
            · exact Or.inl h1
            · exact absurd (Or.inl h2) hhi
          · rcases of_decide_eq_true hj with h1 | h2
            · exact Or.inr h1
            · exact absurd (Or.inr h2) hhi
        rw [ite_eq_left hlo]
    · rw [ite_eq_right hor]; dsimp only [isEqIdx] at hor
      have hhi : ¬(i = eqHighIdx n (by omega) ∨ j = eqHighIdx n (by omega)) := fun h => hor (by
        rcases h with h1 | h2
        · rw [decide_eq_true (Or.inr h1), Bool.true_or]
        · rw [decide_eq_true (Or.inr h2), Bool.or_true])
      have hlo : ¬(i = eqLowIdx n (by omega) ∨ j = eqLowIdx n (by omega)) := fun h => hor (by
        rcases h with h1 | h2
        · rw [decide_eq_true (Or.inl h1), Bool.true_or]
        · rw [decide_eq_true (Or.inl h2), Bool.or_true])
      rw [ite_eq_right hhi, ite_eq_right hlo]
  rwa [← heq]


-- === [RANKJUMP-BLOCK 26-2-8 START: Подъём пары генераторов liftLower + liftUpper в оболочку n + 1] ===

private theorem axis0_side_block_diag (n : Nat) (hn : 4 ≤ n)
    (M : WorkIdx (n + 1) → WorkIdx (n + 1) → Int)
    (hsupp : ∀ i j : WorkIdx (n + 1), M i j ≠ 0 → ((1 <<< 0) ^^^ (j.val + 1)) = i.val + 1)
    (i j : WorkIdx (n + 1)) (hside : isLowerSide n i ≠ isLowerSide n j) : M i j = 0 := by
  by_cases h0 : M i j = 0; exact h0
  exfalso; have hc := hsupp i j h0; dsimp only [isLowerSide] at hside
  by_cases hi : i.val + 1 < 2 ^ n
  · have hj : j.val + 1 < 2 ^ n := lt_two_pow_of_xor_lt_two_pow (by omega : 0 < n) (by rw [hc]; exact hi)
    rw [decide_eq_true hi, decide_eq_true hj] at hside; exact hside rfl
  · have hj : ¬(j.val + 1 < 2 ^ n) := fun hj => hi (by rw [← hc]; exact xor_lt_two_pow_of_shift_lt (by omega : 0 < n) hj)
    rw [decide_eq_false hi, decide_eq_false hj] at hside; exact hside rfl

private theorem lift_sum_compressedL_mem_span (n : Nat) (hn : 4 ≤ n)
    (hlow : ∀ u v : WorkIdx n, DyadicSkewReach (CompressedGen (slTwistCochain (n + 1))) (embedLower u) (embedLower v))
    (hup : ∀ u v : WorkIdx n, DyadicSkewReach (CompressedGen (slTwistCochain (n + 1))) (embedUpper u) (embedUpper v))
    (k : Fin n) :
    DyadicLieSpan (CompressedGen (slTwistCochain (n + 1)))
      (matAdd (liftLower (compressedL (slTwistCochain n) k)) (liftUpper (compressedL (slTwistCochain n) k))) := by
  let k' : Fin (n + 1) := ⟨k.val, Nat.lt_succ_of_lt k.isLt⟩
  rw [← stripEq_compressedL_eq_lift n hn k]
  refine stripEq_mem_span_of_axis_gen n hn hlow hup k (compressedL (slTwistCochain (n + 1)) k')
    (DyadicLieSpan.of_gen (CompressedGen.left k'))
    (fun i => by dsimp only [compressedL]; exact ite_eq_right (shiftLeft_xor_ne_self k'.val (i.val + 1)))
    (fun i j => compressedL_entry_symm_or_skew (n + 1) k' i j)
    (fun i j hne => by
      dsimp only [compressedL, basisCubeIdx, workToCubeIdx, k'] at hne ⊢
      by_cases hc : ((1 <<< k.val) ^^^ (j.val + 1)) = i.val + 1; exact hc; rw [ite_eq_right hc] at hne; exact absurd rfl hne)
    (fun i j hside => ?_)
  rcases Nat.eq_zero_or_pos k.val with hk0 | hkpos
  · have hk_eq : k' = ⟨0, by omega⟩ := Fin.ext hk0
    rw [hk_eq]; refine axis0_side_block_diag n hn _ (fun p q hpq => ?_) i j hside
    dsimp only [compressedL, basisCubeIdx, workToCubeIdx] at hpq
    by_cases hc : ((1 <<< 0) ^^^ (q.val + 1)) = p.val + 1; exact hc; rw [ite_eq_right hc] at hpq; exact absurd rfl hpq
  · obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hkpos)
    have hkm : m < n := by have := k.isLt; omega
    have hk_eq : k' = ⟨m + 1, by omega⟩ := Fin.ext hm
    rw [hk_eq]; exact compressedL_side_block_diag n ⟨m, hkm⟩ (by dsimp only; omega) i j hside

private theorem lift_sum_compressedR_mem_span (n : Nat) (hn : 4 ≤ n)
    (hlow : ∀ u v : WorkIdx n, DyadicSkewReach (CompressedGen (slTwistCochain (n + 1))) (embedLower u) (embedLower v))
    (hup : ∀ u v : WorkIdx n, DyadicSkewReach (CompressedGen (slTwistCochain (n + 1))) (embedUpper u) (embedUpper v))
    (k : Fin n) :
    DyadicLieSpan (CompressedGen (slTwistCochain (n + 1)))
      (matAdd (liftLower (compressedR (slTwistCochain n) k)) (liftUpper (compressedR (slTwistCochain n) k))) := by
  let k' : Fin (n + 1) := ⟨k.val, Nat.lt_succ_of_lt k.isLt⟩
  rw [← stripEq_compressedR_eq_lift n hn k]
  refine stripEq_mem_span_of_axis_gen n hn hlow hup k (compressedR (slTwistCochain (n + 1)) k')
    (DyadicLieSpan.of_gen (CompressedGen.right k'))
    (fun i => by dsimp only [compressedR]; exact ite_eq_right (fun h => shiftLeft_xor_ne_self k'.val (i.val + 1) ((Nat.xor_comm _ _).trans h)))
    (fun i j => compressedR_entry_symm_or_skew (n + 1) k' i j)
    (fun i j hne => by
      dsimp only [compressedR, basisCubeIdx, workToCubeIdx, k'] at hne ⊢
      by_cases hc : ((j.val + 1) ^^^ (1 <<< k.val)) = i.val + 1; exact (Nat.xor_comm _ _).trans hc; rw [ite_eq_right hc] at hne; exact absurd rfl hne)
    (fun i j hside => ?_)
  rcases Nat.eq_zero_or_pos k.val with hk0 | hkpos
  · have hk_eq : k' = ⟨0, by omega⟩ := Fin.ext hk0
    rw [hk_eq]; refine axis0_side_block_diag n hn _ (fun p q hpq => ?_) i j hside
    dsimp only [compressedR, basisCubeIdx, workToCubeIdx] at hpq
    by_cases hc : ((q.val + 1) ^^^ (1 <<< 0)) = p.val + 1; exact (Nat.xor_comm _ _).trans hc; rw [ite_eq_right hc] at hpq; exact absurd rfl hpq
  · obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hkpos)
    have hkm : m < n := by have := k.isLt; omega
    have hk_eq : k' = ⟨m + 1, by omega⟩ := Fin.ext hm
    rw [hk_eq]; exact compressedR_side_block_diag n ⟨m, hkm⟩ (by dsimp only; omega) i j hside

-- === [RANKJUMP-BLOCK 26-3A START: Индуктивный перенос DyadicLieSpan уровня n в диагональную пару n + 1] ===

private theorem matMul_liftLower_liftUpper_zero (n : Nat) (hn : 4 ≤ n) (A B : Mat (workDim n)) :
    matMul (liftLower A) (liftUpper B) = fun _ _ => (0 : Int) := by
  have hp16 := sixteen_le_two_pow hn
  funext p q; dsimp only [matMul, liftLower, liftUpper]
  apply foldl_zero_int; intro k
  by_cases hk1 : k.val < workDim n
  · have hk2 : ¬(2 ^ n ≤ k.val) := by dsimp only [workDim] at hk1; omega
    rw [dite_eq_right hk2, Int.mul_zero]
  · by_cases hp : p.val < workDim n
    · rw [dite_eq_left hp, dite_eq_right hk1, Int.zero_mul]
    · rw [dite_eq_right hp, Int.zero_mul]

private theorem matMul_liftUpper_liftLower_zero (n : Nat) (hn : 4 ≤ n) (A B : Mat (workDim n)) :
    matMul (liftUpper A) (liftLower B) = fun _ _ => (0 : Int) := by
  have hp16 := sixteen_le_two_pow hn
  funext p q; dsimp only [matMul, liftLower, liftUpper]
  apply foldl_zero_int; intro k
  by_cases hk1 : 2 ^ n ≤ k.val
  · have hk2 : ¬(k.val < workDim n) := by dsimp only [workDim]; omega
    rw [dite_eq_right hk2, Int.mul_zero]
  · by_cases hp : 2 ^ n ≤ p.val
    · rw [dite_eq_left hp, dite_eq_right hk1, Int.zero_mul]
    · rw [dite_eq_right hp, Int.zero_mul]

private theorem matComm_lift_diag_pair (n : Nat) (hn : 4 ≤ n) (A B : Mat (workDim n)) :
    matComm (matAdd (liftLower A) (liftUpper A)) (matAdd (liftLower B) (liftUpper B)) =
      matAdd (liftLower (matComm A B)) (liftUpper (matComm A B)) := by
  dsimp only [matComm]
  rw [matMul_add_left, matMul_add_right, matMul_add_right,
      matMul_add_left, matMul_add_right, matMul_add_right,
      matMul_liftLower_liftUpper_zero n hn A B, matMul_liftUpper_liftLower_zero n hn A B,
      matMul_liftLower_liftUpper_zero n hn B A, matMul_liftUpper_liftLower_zero n hn B A,
      ← liftLower_mul (by omega : 2 ≤ n) A B, ← liftUpper_mul (by omega : 2 ≤ n) A B,
      ← liftLower_mul (by omega : 2 ≤ n) B A, ← liftUpper_mul (by omega : 2 ≤ n) B A,
      liftLower_sub, liftUpper_sub]
  funext i j; dsimp only [matAdd, matSub]; omega

private theorem lift_sum_mem_span_of_dyadicLieSpan (n : Nat) (hn : 4 ≤ n)
    (hlow : ∀ u v : WorkIdx n, DyadicSkewReach (CompressedGen (slTwistCochain (n + 1))) (embedLower u) (embedLower v))
    (hup : ∀ u v : WorkIdx n, DyadicSkewReach (CompressedGen (slTwistCochain (n + 1))) (embedUpper u) (embedUpper v))
    {X : Mat (workDim n)} (hX : DyadicLieSpan (CompressedGen (slTwistCochain n)) X) :
    DyadicLieSpan (CompressedGen (slTwistCochain (n + 1)))
      (matAdd (liftLower X) (liftUpper X)) := by
  induction hX with
  | of_gen hg =>
    cases hg with
    | left k => exact lift_sum_compressedL_mem_span n hn hlow hup k
    | right k => exact lift_sum_compressedR_mem_span n hn hlow hup k
  | @add A B _ _ ihA ihB =>
    have heq : matAdd (liftLower (matAdd A B)) (liftUpper (matAdd A B)) =
        matAdd (matAdd (liftLower A) (liftUpper A)) (matAdd (liftLower B) (liftUpper B)) := by
      rw [liftLower_add, liftUpper_add]; funext i j; dsimp only [matAdd]; omega
    rw [heq]; exact DyadicLieSpan.add ihA ihB
  | @smul c A _ ih =>
    have heq : matAdd (liftLower (matSmul c A)) (liftUpper (matSmul c A)) =
        matSmul c (matAdd (liftLower A) (liftUpper A)) := by
      rw [liftLower_smul, liftUpper_smul]; funext i j; dsimp only [matAdd, matSmul]; exact (Int.mul_add c _ _).symm
    rw [heq]; exact DyadicLieSpan.smul c ih
  | @comm A B _ _ ihA ihB =>
    have hc := DyadicLieSpan.comm ihA ihB
    rwa [matComm_lift_diag_pair n hn A B] at hc
  | @div2 A _ ih =>
    have heq : matAdd (liftLower (matSmul 2 A)) (liftUpper (matSmul 2 A)) =
        matSmul 2 (matAdd (liftLower A) (liftUpper A)) := by
      rw [liftLower_smul, liftUpper_smul]; funext i j; dsimp only [matAdd, matSmul]; omega
    rw [heq] at ih; exact DyadicLieSpan.div2 ih

-- === [RANKJUMP-BLOCK 26-3B START: Извлечение диагональной пары elemSkew из HasFullRankJumpCascade n] ===

private theorem lift_sum_elemSkew_of_cascade (n : Nat) (hn : 4 ≤ n)
    (hcasc : HasFullRankJumpCascade (CompressedGen (slTwistCochain n)))
    (hlow : ∀ u v : WorkIdx n, DyadicSkewReach (CompressedGen (slTwistCochain (n + 1))) (embedLower u) (embedLower v))
    (hup : ∀ u v : WorkIdx n, DyadicSkewReach (CompressedGen (slTwistCochain (n + 1))) (embedUpper u) (embedUpper v))
    (u v : WorkIdx n) :
    DyadicLieSpan (CompressedGen (slTwistCochain (n + 1)))
      (matAdd (elemSkew (embedLower u) (embedLower v)) (elemSkew (embedUpper u) (embedUpper v))) := by
  have hreach := chevalley_implies_skew_reach
    (compressedGen_nonempty (by omega : 1 ≤ n) (slTwistCochain n)) hcasc.1 u v
  have hlift := lift_sum_mem_span_of_dyadicLieSpan n hn hlow hup hreach
  rwa [liftLower_elemSkew, liftUpper_elemSkew] at hlift

-- === [RANKJUMP-BLOCK 27-2B START: Универсальное ядро CoreGen4_15 (d ≤ 15) и ограничения L_a, R_b] ===

private def coreL15 (d : Nat) (hd15 : d ≤ 15) (a : Fin 4) : Mat d :=
  fun i j =>
    if ((1 <<< a.val) ^^^ (j.val + 1)) = i.val + 1 then
      slTwistCochain 4 ⟨1 <<< a.val, one_shiftLeft_lt16 a.isLt⟩
                       ⟨j.val + 1, by have := j.isLt; omega⟩
    else 0

private def coreR15 (d : Nat) (hd15 : d ≤ 15) (b : Fin 4) : Mat d :=
  fun i j =>
    if ((j.val + 1) ^^^ (1 <<< b.val)) = i.val + 1 then
      slTwistCochain 4 ⟨j.val + 1, by have := j.isLt; omega⟩
                       ⟨1 <<< b.val, one_shiftLeft_lt16 b.isLt⟩
    else 0

private inductive CoreGen4_15 (d : Nat) (hd15 : d ≤ 15) : Mat d → Prop where
  | genL (a : Fin 4) : CoreGen4_15 d hd15 (coreL15 d hd15 a)
  | genR (b : Fin 4) : CoreGen4_15 d hd15 (coreR15 d hd15 b)

private theorem restrictTopLeft_compressedL_eq_coreL15 {n d : Nat} (hn : 4 ≤ n)
    (hd : d ≤ workDim n) (hd15 : d ≤ 15) (a : Fin 4) :
    restrictTopLeft hd (compressedL (slTwistCochain n) ⟨a.val, Nat.lt_of_lt_of_le a.isLt hn⟩) =
    coreL15 d hd15 a := by
  have _ := hd15
  funext i j; dsimp only [restrictTopLeft, compressedL, coreL15, basisCubeIdx, workToCubeIdx]
  by_cases heq : ((1 <<< a.val) ^^^ (j.val + 1)) = i.val + 1
  · rw [ite_eq_left heq, ite_eq_left heq]
    exact slTwistCochain_eq_four hn _ _ (one_shiftLeft_lt16 a.isLt) (by have := j.isLt; omega)
  · rw [ite_eq_right heq, ite_eq_right heq]

private theorem restrictTopLeft_compressedR_eq_coreR15 {n d : Nat} (hn : 4 ≤ n)
    (hd : d ≤ workDim n) (hd15 : d ≤ 15) (b : Fin 4) :
    restrictTopLeft hd (compressedR (slTwistCochain n) ⟨b.val, Nat.lt_of_lt_of_le b.isLt hn⟩) =
    coreR15 d hd15 b := by
  have _ := hd15
  funext i j; dsimp only [restrictTopLeft, compressedR, coreR15, basisCubeIdx, workToCubeIdx]
  by_cases heq : ((j.val + 1) ^^^ (1 <<< b.val)) = i.val + 1
  · rw [ite_eq_left heq, ite_eq_left heq]
    exact slTwistCochain_eq_four hn _ _ (by have := j.isLt; omega) (one_shiftLeft_lt16 b.isLt)
  · rw [ite_eq_right heq, ite_eq_right heq]

-- === [RANKJUMP-BLOCK 27-2C START: Подъём ядра CoreGen4_15 для n = 4 (d = 14) и n ≥ 5 (d = 15)] ===

private theorem core14_pureLieSpan_to_span4 {A : Mat 14}
    (hA : PureLieSpan (CoreGen4_15 14 (by decide)) A) :
    DyadicLieSpan (CompressedGen (slTwistCochain 4)) A := by
  induction hA with
  | of_gen hg =>
    cases hg with
    | genL a =>
      have heq : coreL15 14 (by decide) a = compressedL (slTwistCochain 4) a := by
        funext i j; rfl
      rw [heq]; exact DyadicLieSpan.of_gen (CompressedGen.left a)
    | genR b =>
      have heq : coreR15 14 (by decide) b = compressedR (slTwistCochain 4) b := by
        funext i j; rfl
      rw [heq]; exact DyadicLieSpan.of_gen (CompressedGen.right b)
  | add _ _ ih1 ih2 => exact DyadicLieSpan.add ih1 ih2
  | smul c _ ih => exact DyadicLieSpan.smul c ih
  | comm _ _ ih1 ih2 => exact DyadicLieSpan.comm ih1 ih2

private theorem lift_coreGen4_15_exists {n : Nat} (hn : 5 ≤ n) {A : Mat 15}
    (hA : PureLieSpan (CoreGen4_15 15 (Nat.le_refl 15)) A) :
    have hd15 : 15 ≤ workDim n := by
      have hp32 : 32 ≤ 2 ^ n := Nat.pow_le_pow_right (by decide : 1 ≤ 2) hn
      dsimp only [workDim]; omega
    ∃ M : Mat (workDim n), DyadicLieSpan (CompressedGen (slTwistCochain n)) M ∧
      IsTopLeftBlock 15 M ∧ restrictTopLeft hd15 M = A := by
  intro hd15
  refine lift_pureLieSpan_exists hd15 _ (CoreGen4_15 15 (Nat.le_refl 15)) (fun G hG => ?_) hA
  cases hG with
  | genL a =>
    let a' : Fin n := ⟨a.val, Nat.lt_of_lt_of_le a.isLt (by omega)⟩
    refine ⟨compressedL (slTwistCochain n) a', CompressedGen.left a',
      fun i j hsep => axis_shift_subcube_off_diag_zero (m := 4) a.isLt _ (fun p q hpq => ?_) i j hsep,
      restrictTopLeft_compressedL_eq_coreL15 (by omega) hd15 (Nat.le_refl 15) a⟩
    dsimp only [compressedL, basisCubeIdx, workToCubeIdx, a'] at hpq
    by_cases hc : ((1 <<< a.val) ^^^ (q.val + 1)) = p.val + 1
    · exact hc
    · rw [ite_eq_right hc] at hpq; exact absurd rfl hpq
  | genR b =>
    let b' : Fin n := ⟨b.val, Nat.lt_of_lt_of_le b.isLt (by omega)⟩
    refine ⟨compressedR (slTwistCochain n) b', CompressedGen.right b',
      fun i j hsep => axis_shift_subcube_off_diag_zero (m := 4) b.isLt _ (fun p q hpq => ?_) i j hsep,
      restrictTopLeft_compressedR_eq_coreR15 (by omega) hd15 (Nat.le_refl 15) b⟩
    dsimp only [compressedR, basisCubeIdx, workToCubeIdx, b'] at hpq
    by_cases hc : ((q.val + 1) ^^^ (1 <<< b.val)) = p.val + 1
    · exact (Nat.xor_comm _ _).trans hc
    · rw [ite_eq_right hc] at hpq; exact absurd rfl hpq

-- === [RANKJUMP-BLOCK 27-3A START: Базис матричных единиц и коммутаторы в PureLieSpan (CoreGen4_15 d)] ===

private def cSkew15 {d : Nat} (u v : Fin d) : Mat d := elemSkew u v
private def cSym15 {d : Nat} (u v : Fin d) : Mat d := elemSym u v

private theorem cSkew15_symm {d : Nat} {hd15 : d ≤ 15} {u v : Fin d}
    (h : PureLieSpan (CoreGen4_15 d hd15) (cSkew15 u v)) :
    PureLieSpan (CoreGen4_15 d hd15) (cSkew15 v u) := by
  have heq : matSmul (-1) (cSkew15 u v) = cSkew15 v u := by
    funext i j; dsimp only [matSmul, cSkew15, elemSkew, matSub]; omega
  rw [← heq]; exact PureLieSpan.smul (-1) h

private theorem cSkew15_trans {d : Nat} {hd15 : d ≤ 15} {u v w : Fin d}
    (huv : u ≠ v) (huw : u ≠ w) (hvw : v ≠ w)
    (h1 : PureLieSpan (CoreGen4_15 d hd15) (cSkew15 u v))
    (h2 : PureLieSpan (CoreGen4_15 d hd15) (cSkew15 v w)) :
    PureLieSpan (CoreGen4_15 d hd15) (cSkew15 u w) := by
  have hc := PureLieSpan.comm h1 h2
  have heq : matComm (cSkew15 u v) (cSkew15 v w) = cSkew15 u w :=
    comm_elemSkew_chain u v w huv huw hvw
  rwa [heq] at hc

private theorem cSym15_symm {d : Nat} {hd15 : d ≤ 15} {u v : Fin d}
    (h : PureLieSpan (CoreGen4_15 d hd15) (cSym15 u v)) :
    PureLieSpan (CoreGen4_15 d hd15) (cSym15 v u) := by
  have heq : cSym15 u v = cSym15 v u := elemSym_symm u v
  rwa [← heq]

private theorem cSym15_transport {d : Nat} {hd15 : d ≤ 15} {a b c : Fin d}
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (hsym : PureLieSpan (CoreGen4_15 d hd15) (cSym15 a b))
    (hsk : PureLieSpan (CoreGen4_15 d hd15) (cSkew15 b c)) :
    PureLieSpan (CoreGen4_15 d hd15) (cSym15 a c) := by
  have hc := PureLieSpan.comm hsym hsk
  have heq : matComm (cSym15 a b) (cSkew15 b c) = cSym15 a c :=
    comm_elemSym_elemSkew a b c hab hac hbc
  rwa [heq] at hc

private theorem cSkew15_of_two_sym {d : Nat} {hd15 : d ≤ 15} {a b c : Fin d}
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (h1 : PureLieSpan (CoreGen4_15 d hd15) (cSym15 a b))
    (h2 : PureLieSpan (CoreGen4_15 d hd15) (cSym15 b c)) :
    PureLieSpan (CoreGen4_15 d hd15) (cSkew15 a c) := by
  have hc := PureLieSpan.comm h1 h2
  have heq : matComm (cSym15 a b) (cSym15 b c) = cSkew15 a c :=
    comm_elemSym_chain a b c hab hac hbc
  rwa [heq] at hc


-- === [RANKJUMP-BLOCK 27-3B-1 START: Базовые элементы A_{1,7}+A_{12,6}, 2•A_{5,6} и полюсные шаги на Fin 14] ===

private theorem cSkew14_pair_1_7_12_6 :
    PureLieSpan (CoreGen4_15 14 (by decide))
      (matAdd (cSkew15 (1 : Fin 14) 7) (cSkew15 (12 : Fin 14) 6)) := by
  have heq : matComm (matComm (coreL15 14 (by decide) 1) (coreL15 14 (by decide) 2))
                     (matComm (coreL15 14 (by decide) 2) (coreL15 14 (by decide) 3)) =
      matAdd (cSkew15 (1 : Fin 14) 7) (cSkew15 (12 : Fin 14) 6) := by
    funext i j; revert i j; decide
  rw [← heq]
  exact PureLieSpan.comm
    (PureLieSpan.comm (PureLieSpan.of_gen (CoreGen4_15.genL 1)) (PureLieSpan.of_gen (CoreGen4_15.genL 2)))
    (PureLieSpan.comm (PureLieSpan.of_gen (CoreGen4_15.genL 2)) (PureLieSpan.of_gen (CoreGen4_15.genL 3)))

private theorem cTwoSkew14_5_6 :
    PureLieSpan (CoreGen4_15 14 (by decide)) (matSmul 2 (cSkew15 (5 : Fin 14) 6)) := by
  have hQ0 : PureLieSpan (CoreGen4_15 14 (by decide))
      (matAdd (coreL15 14 (by decide) 0) (matSmul (-1) (coreR15 14 (by decide) 0))) :=
    PureLieSpan.add (PureLieSpan.of_gen (CoreGen4_15.genL 0))
      (PureLieSpan.smul (-1) (PureLieSpan.of_gen (CoreGen4_15.genR 0)))
  have heq : matAdd (coreL15 14 (by decide) 0) (matSmul (-1) (coreR15 14 (by decide) 0)) =
      matSmul 2 (cSkew15 (5 : Fin 14) 6) := by
    funext i j; revert i j; decide
  rwa [heq] at hQ0

private theorem cSym14_stepL (a : Fin 4) (u v u' : Fin 14)
    (hsk : PureLieSpan (CoreGen4_15 14 (by decide)) (cSkew15 u v))
    (heq : ∀ i j : Fin 14, matComm (coreL15 14 (by decide) a) (cSkew15 u v) i j = cSym15 u' v i j) :
    PureLieSpan (CoreGen4_15 14 (by decide)) (cSym15 u' v) := by
  have hmat : matComm (coreL15 14 (by decide) a) (cSkew15 u v) = cSym15 u' v :=
    funext fun i => funext fun j => heq i j
  rw [← hmat]; exact PureLieSpan.comm (PureLieSpan.of_gen (CoreGen4_15.genL a)) hsk

private theorem cSkew14_stepL (a : Fin 4) (u v u' : Fin 14)
    (hsym : PureLieSpan (CoreGen4_15 14 (by decide)) (cSym15 u v))
    (heq : ∀ i j : Fin 14, matComm (coreL15 14 (by decide) a) (cSym15 u v) i j = cSkew15 u' v i j) :
    PureLieSpan (CoreGen4_15 14 (by decide)) (cSkew15 u' v) := by
  have hmat : matComm (coreL15 14 (by decide) a) (cSym15 u v) = cSkew15 u' v :=
    funext fun i => funext fun j => heq i j
  rw [← hmat]; exact PureLieSpan.comm (PureLieSpan.of_gen (CoreGen4_15.genL a)) hsym

-- === [RANKJUMP-BLOCK 27-3B-2 START: Базовые рёбра масштаба 16 и 256 (5-6, 5-12, 12-6, 1-7) на Fin 14] ===

private theorem c16_skew_5_6 :
    PureLieSpan (CoreGen4_15 14 (by decide)) (matSmul 16 (cSkew15 (5 : Fin 14) 6)) := by
  have heq : matSmul 8 (matSmul 2 (cSkew15 (5 : Fin 14) 6)) = matSmul 16 (cSkew15 (5 : Fin 14) 6) := by
    funext i j; dsimp only [matSmul]; omega
  rw [← heq]; exact PureLieSpan.smul 8 cTwoSkew14_5_6

private theorem c16_skew_5_12 :
    PureLieSpan (CoreGen4_15 14 (by decide)) (matSmul 16 (cSkew15 (5 : Fin 14) 12)) := by
  have hc := PureLieSpan.comm c16_skew_5_6 cSkew14_pair_1_7_12_6
  have heq : matSmul (-1) (matComm (matSmul 16 (cSkew15 (5 : Fin 14) 6))
      (matAdd (cSkew15 (1 : Fin 14) 7) (cSkew15 (12 : Fin 14) 6))) =
      matSmul 16 (cSkew15 (5 : Fin 14) 12) := by
    funext i j; revert i j; decide
  rw [← heq]; exact PureLieSpan.smul (-1) hc

private theorem c256_skew_12_6 :
    PureLieSpan (CoreGen4_15 14 (by decide)) (matSmul 256 (cSkew15 (12 : Fin 14) 6)) := by
  have h1 : PureLieSpan (CoreGen4_15 14 (by decide)) (matSmul 16 (cSkew15 (12 : Fin 14) 5)) := by
    have heq : matSmul (-1) (matSmul 16 (cSkew15 (5 : Fin 14) 12)) = matSmul 16 (cSkew15 (12 : Fin 14) 5) := by
      funext i j; dsimp only [matSmul, cSkew15, elemSkew, matSub]; omega
    rw [← heq]; exact PureLieSpan.smul (-1) c16_skew_5_12
  have hc := PureLieSpan.comm h1 c16_skew_5_6
  have heq : matComm (matSmul 16 (cSkew15 (12 : Fin 14) 5)) (matSmul 16 (cSkew15 (5 : Fin 14) 6)) =
      matSmul 256 (cSkew15 (12 : Fin 14) 6) := by
    funext i j; revert i j; decide
  rwa [heq] at hc

private theorem c256_skew_1_7 :
    PureLieSpan (CoreGen4_15 14 (by decide)) (matSmul 256 (cSkew15 (1 : Fin 14) 7)) := by
  have hpair := PureLieSpan.smul 256 cSkew14_pair_1_7_12_6
  have hsub := PureLieSpan.add hpair (PureLieSpan.smul (-1) c256_skew_12_6)
  have heq : matAdd (matSmul 256 (matAdd (cSkew15 (1 : Fin 14) 7) (cSkew15 (12 : Fin 14) 6)))
      (matSmul (-1) (matSmul 256 (cSkew15 (12 : Fin 14) 6))) =
      matSmul 256 (cSkew15 (1 : Fin 14) 7) := by
    funext i j; dsimp only [matAdd, matSmul]; omega
  rwa [heq] at hsub

-- === [RANKJUMP-BLOCK 27-3C-1 START: Комбинаторы масштаба 256 и ветви дерева 3-12, 13-6 на Fin 14] ===

private theorem c256_stepL_to_sym (a : Fin 4) (sgn : Int) (hsgn : sgn = 256 ∨ sgn = -256)
    (u v u' : Fin 14)
    (hsk : PureLieSpan (CoreGen4_15 14 (by decide)) (matSmul 256 (cSkew15 u v)))
    (heq : ∀ i j : Fin 14, matComm (coreL15 14 (by decide) a) (matSmul 256 (cSkew15 u v)) i j =
      matSmul sgn (cSym15 u' v) i j) :
    PureLieSpan (CoreGen4_15 14 (by decide)) (matSmul 256 (cSym15 u' v)) := by
  have hmat : matComm (coreL15 14 (by decide) a) (matSmul 256 (cSkew15 u v)) = matSmul sgn (cSym15 u' v) :=
    funext fun i => funext fun j => heq i j
  have hc := PureLieSpan.comm (PureLieSpan.of_gen (CoreGen4_15.genL a)) hsk
  rw [hmat] at hc
  rcases hsgn with rfl | rfl
  · exact hc
  · have h1 : matSmul (-1) (matSmul (-256) (cSym15 u' v)) = matSmul 256 (cSym15 u' v) := by
      funext i j; dsimp only [matSmul]; omega
    rw [← h1]; exact PureLieSpan.smul (-1) hc

private theorem c256_stepL_to_skew (a : Fin 4) (sgn : Int) (hsgn : sgn = 256 ∨ sgn = -256)
    (u v u' : Fin 14)
    (hsym : PureLieSpan (CoreGen4_15 14 (by decide)) (matSmul 256 (cSym15 u v)))
    (heq : ∀ i j : Fin 14, matComm (coreL15 14 (by decide) a) (matSmul 256 (cSym15 u v)) i j =
      matSmul sgn (cSkew15 u' v) i j) :
    PureLieSpan (CoreGen4_15 14 (by decide)) (matSmul 256 (cSkew15 u' v)) := by
  have hmat : matComm (coreL15 14 (by decide) a) (matSmul 256 (cSym15 u v)) = matSmul sgn (cSkew15 u' v) :=
    funext fun i => funext fun j => heq i j
  have hc := PureLieSpan.comm (PureLieSpan.of_gen (CoreGen4_15.genL a)) hsym
  rw [hmat] at hc
  rcases hsgn with rfl | rfl
  · exact hc
  · have h1 : matSmul (-1) (matSmul (-256) (cSkew15 u' v)) = matSmul 256 (cSkew15 u' v) := by
      funext i j; dsimp only [matSmul]; omega
    rw [← h1]; exact PureLieSpan.smul (-1) hc

private theorem c256_skew_5_12 :
    PureLieSpan (CoreGen4_15 14 (by decide)) (matSmul 256 (cSkew15 (5 : Fin 14) 12)) := by
  have heq : matSmul 16 (matSmul 16 (cSkew15 (5 : Fin 14) 12)) = matSmul 256 (cSkew15 (5 : Fin 14) 12) := by
    funext i j; dsimp only [matSmul]; omega
  rw [← heq]; exact PureLieSpan.smul 16 c16_skew_5_12

private theorem c256_sym_3_12 :
    PureLieSpan (CoreGen4_15 14 (by decide)) (matSmul 256 (cSym15 (3 : Fin 14) 12)) :=
  c256_stepL_to_sym 1 256 (Or.inl rfl) 5 12 3 c256_skew_5_12 (by intro i j; revert i j; decide)

private theorem c256_sym_13_6 :
    PureLieSpan (CoreGen4_15 14 (by decide)) (matSmul 256 (cSym15 (13 : Fin 14) 6)) := by
  have h56 : PureLieSpan (CoreGen4_15 14 (by decide)) (matSmul 256 (cSkew15 (5 : Fin 14) 6)) := by
    have heq : matSmul 16 (matSmul 16 (cSkew15 (5 : Fin 14) 6)) = matSmul 256 (cSkew15 (5 : Fin 14) 6) := by
      funext i j; dsimp only [matSmul]; omega
    rw [← heq]; exact PureLieSpan.smul 16 c16_skew_5_6
  exact c256_stepL_to_sym 3 256 (Or.inl rfl) 5 6 13 h56 (by intro i j; revert i j; decide)

-- === [RANKJUMP-BLOCK 27-3C-2 START: Одиночные рёбра масштаба 256 (8-3, 9-7, 4-6) на Fin 14] ===

private theorem c256_sym_symm {u v : Fin 14}
    (h : PureLieSpan (CoreGen4_15 14 (by decide)) (matSmul 256 (cSym15 u v))) :
    PureLieSpan (CoreGen4_15 14 (by decide)) (matSmul 256 (cSym15 v u)) := by
  have heq : matSmul 256 (cSym15 u v) = matSmul 256 (cSym15 v u) := by
    funext i j; dsimp only [matSmul, cSym15, elemSym, matAdd]; omega
  rwa [← heq]

private theorem c256_skew_8_3 :
    PureLieSpan (CoreGen4_15 14 (by decide)) (matSmul 256 (cSkew15 (8 : Fin 14) 3)) :=
  c256_stepL_to_skew 2 256 (Or.inl rfl) 12 3 8 (c256_sym_symm c256_sym_3_12)
    (by intro i j; revert i j; decide)

private theorem c256_sym_9_7 :
    PureLieSpan (CoreGen4_15 14 (by decide)) (matSmul 256 (cSym15 (9 : Fin 14) 7)) :=
  c256_stepL_to_sym 3 256 (Or.inl rfl) 1 7 9 c256_skew_1_7
    (by intro i j; revert i j; decide)

private theorem c256_sym_4_6 :
    PureLieSpan (CoreGen4_15 14 (by decide)) (matSmul 256 (cSym15 (4 : Fin 14) 6)) :=
  c256_stepL_to_sym 3 256 (Or.inl rfl) 12 6 4 c256_skew_12_6
    (by intro i j; revert i j; decide)

-- === [RANKJUMP-BLOCK 27-3C-3 START: Вершины 0, 11, 10 дерева на Fin 14 в масштабе 65536] ===

private theorem c65536_sym_4_5 :
    PureLieSpan (CoreGen4_15 14 (by decide)) (matSmul 65536 (cSym15 (4 : Fin 14) 5)) := by
  have h56 : PureLieSpan (CoreGen4_15 14 (by decide)) (matSmul 256 (cSkew15 (5 : Fin 14) 6)) := by
    have heq : matSmul 16 (matSmul 16 (cSkew15 (5 : Fin 14) 6)) = matSmul 256 (cSkew15 (5 : Fin 14) 6) := by
      funext i j; dsimp only [matSmul]; omega
    rw [← heq]; exact PureLieSpan.smul 16 c16_skew_5_6
  have hc := PureLieSpan.comm c256_sym_4_6 h56
  have heq : matComm (matSmul 256 (cSym15 (4 : Fin 14) 6)) (matSmul 256 (cSkew15 (5 : Fin 14) 6)) =
      matSmul (-65536) (cSym15 (4 : Fin 14) 5) := by
    funext i j; revert i j; decide
  rw [heq] at hc
  have hpos : matSmul (-1) (matSmul (-65536) (cSym15 (4 : Fin 14) 5)) =
      matSmul 65536 (cSym15 (4 : Fin 14) 5) := by
    funext i j; dsimp only [matSmul]; omega
  rw [← hpos]; exact PureLieSpan.smul (-1) hc

private theorem c65536_sym_0_3 :
    PureLieSpan (CoreGen4_15 14 (by decide)) (matSmul 65536 (cSym15 (0 : Fin 14) 3)) := by
  have h56 : PureLieSpan (CoreGen4_15 14 (by decide)) (matSmul 65536 (cSkew15 (5 : Fin 14) 6)) := by
    have heq : matSmul 4096 (matSmul 16 (cSkew15 (5 : Fin 14) 6)) = matSmul 65536 (cSkew15 (5 : Fin 14) 6) := by
      funext i j; dsimp only [matSmul]; omega
    rw [← heq]; exact PureLieSpan.smul 4096 c16_skew_5_6
  have hL1 := PureLieSpan.comm (PureLieSpan.of_gen (CoreGen4_15.genL 1)) c65536_sym_4_5
  have h43 : PureLieSpan (CoreGen4_15 14 (by decide)) (matSmul 65536 (cSkew15 (4 : Fin 14) 3)) := by
    have hsum := PureLieSpan.smul (-1) (PureLieSpan.add hL1 h56)
    have heq : matSmul (-1) (matAdd (matComm (coreL15 14 (by decide) 1) (matSmul 65536 (cSym15 (4 : Fin 14) 5)))
        (matSmul 65536 (cSkew15 (5 : Fin 14) 6))) = matSmul 65536 (cSkew15 (4 : Fin 14) 3) := by
      funext i j; revert i j; decide
    rwa [heq] at hsum
  have hL2 := PureLieSpan.comm (PureLieSpan.of_gen (CoreGen4_15.genL 2)) h43
  have heq : matComm (coreL15 14 (by decide) 2) (matSmul 65536 (cSkew15 (4 : Fin 14) 3)) =
      matSmul 65536 (cSym15 (0 : Fin 14) 3) := by
    funext i j; revert i j; decide
  rwa [heq] at hL2

private theorem c65536_skew_0_11 :
    PureLieSpan (CoreGen4_15 14 (by decide)) (matSmul 65536 (cSkew15 (0 : Fin 14) 11)) := by
  have h83 : PureLieSpan (CoreGen4_15 14 (by decide)) (matSmul 65536 (cSkew15 (8 : Fin 14) 3)) := by
    have heq : matSmul 256 (matSmul 256 (cSkew15 (8 : Fin 14) 3)) = matSmul 65536 (cSkew15 (8 : Fin 14) 3) := by
      funext i j; dsimp only [matSmul]; omega
    rw [← heq]; exact PureLieSpan.smul 256 c256_skew_8_3
  have hL3 := PureLieSpan.comm (PureLieSpan.of_gen (CoreGen4_15.genL 3)) c65536_sym_0_3
  have hsum := PureLieSpan.smul (-1) (PureLieSpan.add hL3 (PureLieSpan.smul (-1) h83))
  have heq : matSmul (-1) (matAdd (matComm (coreL15 14 (by decide) 3) (matSmul 65536 (cSym15 (0 : Fin 14) 3)))
      (matSmul (-1) (matSmul 65536 (cSkew15 (8 : Fin 14) 3)))) = matSmul 65536 (cSkew15 (0 : Fin 14) 11) := by
    funext i j; revert i j; decide
  rwa [heq] at hsum

private theorem c65536_skew_10_12 :
    PureLieSpan (CoreGen4_15 14 (by decide)) (matSmul 65536 (cSkew15 (10 : Fin 14) 12)) := by
  have hc := PureLieSpan.comm c256_skew_8_3 c256_sym_3_12
  have h812 : PureLieSpan (CoreGen4_15 14 (by decide)) (matSmul 65536 (cSym15 (8 : Fin 14) 12)) := by
    have heq : matComm (matSmul 256 (cSkew15 (8 : Fin 14) 3)) (matSmul 256 (cSym15 (3 : Fin 14) 12)) =
        matSmul 65536 (cSym15 (8 : Fin 14) 12) := by
      funext i j; revert i j; decide
    rwa [heq] at hc
  have hL1 := PureLieSpan.comm (PureLieSpan.of_gen (CoreGen4_15.genL 1)) h812
  have heq : matComm (coreL15 14 (by decide) 1) (matSmul 65536 (cSym15 (8 : Fin 14) 12)) =
      matSmul 65536 (cSkew15 (10 : Fin 14) 12) := by
    funext i j; revert i j; decide
  rwa [heq] at hL1


-- === [RANKJUMP-BLOCK 27-3C-4 START: Закрытие последней вершины 2 (ребро 2-12) на Fin 14] ===

private theorem c16777216_sym_2_12 :
    PureLieSpan (CoreGen4_15 14 (by decide)) (matSmul 16777216 (cSym15 (2 : Fin 14) 12)) := by
  have hc := PureLieSpan.comm c65536_sym_0_3 c256_sym_3_12
  have h012 : PureLieSpan (CoreGen4_15 14 (by decide)) (matSmul 16777216 (cSkew15 (0 : Fin 14) 12)) := by
    have heq : matComm (matSmul 65536 (cSym15 (0 : Fin 14) 3)) (matSmul 256 (cSym15 (3 : Fin 14) 12)) =
        matSmul 16777216 (cSkew15 (0 : Fin 14) 12) := by
      funext i j; revert i j; decide
    rwa [heq] at hc
  have hL1 := PureLieSpan.comm (PureLieSpan.of_gen (CoreGen4_15.genL 1)) h012
  have heq : matComm (coreL15 14 (by decide) 1) (matSmul 16777216 (cSkew15 (0 : Fin 14) 12)) =
      matSmul 16777216 (cSym15 (2 : Fin 14) 12) := by
    funext i j; revert i j; decide
  rwa [heq] at hL1

-- === [RANKJUMP-BLOCK 27-3D-1 START: Снятие диадических масштабов 2^4, 2^8, 2^16, 2^24 через div2] ===

private theorem dyadic_div_pow2_4 {m : Nat} {Gen : Mat m → Prop} {A : Mat m}
    (h : DyadicLieSpan Gen (matSmul 16 A)) : DyadicLieSpan Gen A := by
  have h1 : matSmul 16 A = matSmul 2 (matSmul 2 (matSmul 2 (matSmul 2 A))) := by
    funext i j; dsimp only [matSmul]; omega
  rw [h1] at h
  exact DyadicLieSpan.div2 (DyadicLieSpan.div2 (DyadicLieSpan.div2 (DyadicLieSpan.div2 h)))

private theorem dyadic_div_pow2_8 {m : Nat} {Gen : Mat m → Prop} {A : Mat m}
    (h : DyadicLieSpan Gen (matSmul 256 A)) : DyadicLieSpan Gen A := by
  have h1 : matSmul 256 A = matSmul 16 (matSmul 16 A) := by
    funext i j; dsimp only [matSmul]; omega
  rw [h1] at h
  exact dyadic_div_pow2_4 (dyadic_div_pow2_4 h)

private theorem dyadic_div_pow2_16 {m : Nat} {Gen : Mat m → Prop} {A : Mat m}
    (h : DyadicLieSpan Gen (matSmul 65536 A)) : DyadicLieSpan Gen A := by
  have h1 : matSmul 65536 A = matSmul 256 (matSmul 256 A) := by
    funext i j; dsimp only [matSmul]; omega
  rw [h1] at h
  exact dyadic_div_pow2_8 (dyadic_div_pow2_8 h)

private theorem dyadic_div_pow2_24 {m : Nat} {Gen : Mat m → Prop} {A : Mat m}
    (h : DyadicLieSpan Gen (matSmul 16777216 A)) : DyadicLieSpan Gen A := by
  have h1 : matSmul 16777216 A = matSmul 65536 (matSmul 256 A) := by
    funext i j; dsimp only [matSmul]; omega
  rw [h1] at h
  exact dyadic_div_pow2_8 (dyadic_div_pow2_16 h)

-- === [RANKJUMP-BLOCK 27-3D-2 START: Вектор 14 базовых рёбер остовного дерева на Fin 14] ===

private theorem reach4_core_edges :
    DyadicSkewReach (CompressedGen (slTwistCochain 4)) (5 : Fin 14) (6 : Fin 14) ∧
    DyadicSkewReach (CompressedGen (slTwistCochain 4)) (5 : Fin 14) (12 : Fin 14) ∧
    DyadicSkewReach (CompressedGen (slTwistCochain 4)) (12 : Fin 14) (6 : Fin 14) ∧
    DyadicSkewReach (CompressedGen (slTwistCochain 4)) (1 : Fin 14) (7 : Fin 14) ∧
    DyadicLieSpan (CompressedGen (slTwistCochain 4)) (elemSym (3 : Fin 14) (12 : Fin 14)) ∧
    DyadicLieSpan (CompressedGen (slTwistCochain 4)) (elemSym (13 : Fin 14) (6 : Fin 14)) ∧
    DyadicSkewReach (CompressedGen (slTwistCochain 4)) (8 : Fin 14) (3 : Fin 14) ∧
    DyadicLieSpan (CompressedGen (slTwistCochain 4)) (elemSym (9 : Fin 14) (7 : Fin 14)) ∧
    DyadicLieSpan (CompressedGen (slTwistCochain 4)) (elemSym (4 : Fin 14) (6 : Fin 14)) ∧
    DyadicLieSpan (CompressedGen (slTwistCochain 4)) (elemSym (4 : Fin 14) (5 : Fin 14)) ∧
    DyadicLieSpan (CompressedGen (slTwistCochain 4)) (elemSym (0 : Fin 14) (3 : Fin 14)) ∧
    DyadicSkewReach (CompressedGen (slTwistCochain 4)) (0 : Fin 14) (11 : Fin 14) ∧
    DyadicSkewReach (CompressedGen (slTwistCochain 4)) (10 : Fin 14) (12 : Fin 14) ∧
    DyadicLieSpan (CompressedGen (slTwistCochain 4)) (elemSym (2 : Fin 14) (12 : Fin 14)) :=
  ⟨dyadic_div_pow2_4 (core14_pureLieSpan_to_span4 c16_skew_5_6),
   dyadic_div_pow2_4 (core14_pureLieSpan_to_span4 c16_skew_5_12),
   dyadic_div_pow2_8 (core14_pureLieSpan_to_span4 c256_skew_12_6),
   dyadic_div_pow2_8 (core14_pureLieSpan_to_span4 c256_skew_1_7),
   dyadic_div_pow2_8 (core14_pureLieSpan_to_span4 c256_sym_3_12),
   dyadic_div_pow2_8 (core14_pureLieSpan_to_span4 c256_sym_13_6),
   dyadic_div_pow2_8 (core14_pureLieSpan_to_span4 c256_skew_8_3),
   dyadic_div_pow2_8 (core14_pureLieSpan_to_span4 c256_sym_9_7),
   dyadic_div_pow2_8 (core14_pureLieSpan_to_span4 c256_sym_4_6),
   dyadic_div_pow2_16 (core14_pureLieSpan_to_span4 c65536_sym_4_5),
   dyadic_div_pow2_16 (core14_pureLieSpan_to_span4 c65536_sym_0_3),
   dyadic_div_pow2_16 (core14_pureLieSpan_to_span4 c65536_skew_0_11),
   dyadic_div_pow2_16 (core14_pureLieSpan_to_span4 c65536_skew_10_12),
   dyadic_div_pow2_24 (core14_pureLieSpan_to_span4 c16777216_sym_2_12)⟩

-- === [RANKJUMP-BLOCK 27-3E-1A-1 START: Микро-леммы w4, w4_ne и точный коммутатор R_0 с S_{4,5}] ===

private def w4 (k : Nat) (hk : k < 14 := by decide) : Fin (workDim 4) := ⟨k, hk⟩

private theorem w4_ne {a b : Nat} {ha : a < 14} {hb : b < 14} (hab : a ≠ b) :
    w4 a ha ≠ w4 b hb := by
  intro h; exact hab (congrArg Fin.val h)

private theorem comm_R0_sym4_5_eq :
    matComm (compressedR (slTwistCochain 4) (⟨0, by decide⟩ : Fin 4)) (elemSym (w4 4) (w4 5)) =
      matSub (elemSym (w4 4) (w4 6)) (elemSym (w4 3) (w4 5)) := by
  have h14 : ∀ (i j : Fin 14),
      matComm (coreR15 14 (by decide) ⟨0, by decide⟩) (elemSym ⟨4, by decide⟩ ⟨5, by decide⟩) i j =
      matSub (elemSym ⟨4, by decide⟩ ⟨6, by decide⟩) (elemSym ⟨3, by decide⟩ ⟨5, by decide⟩) i j := by decide
  funext i j
  have hij := h14 ⟨i.val, i.isLt⟩ ⟨j.val, j.isLt⟩
  dsimp only [matComm, matSub, matMul, compressedR, coreR15, elemSym, matAdd, elemE,
    basisCubeIdx, workToCubeIdx, slTwistCochain, w4] at hij ⊢
  exact hij

-- === [RANKJUMP-BLOCK 27-3E-1A-2 START: Микро-леммы коммутатора L_3 с S_{4,5} и моста {13, 4}] ===

private theorem comm_L3_sym4_5_eq :
    matComm (compressedL (slTwistCochain 4) (⟨3, by decide⟩ : Fin 4)) (elemSym (w4 4) (w4 5)) =
      matAdd (matSmul (-1) (elemSkew (w4 5) (w4 12))) (elemSkew (w4 13) (w4 4)) := by
  have h14 : ∀ (i j : Fin 14),
      matComm (coreL15 14 (by decide) ⟨3, by decide⟩) (elemSym ⟨4, by decide⟩ ⟨5, by decide⟩) i j =
      matAdd (matSmul (-1) (elemSkew ⟨5, by decide⟩ ⟨12, by decide⟩)) (elemSkew ⟨13, by decide⟩ ⟨4, by decide⟩) i j := by decide
  funext i j
  have hij := h14 ⟨i.val, i.isLt⟩ ⟨j.val, j.isLt⟩
  dsimp only [matComm, matSub, matMul, compressedL, coreL15, elemSym, elemSkew, matAdd, matSmul, elemE,
    basisCubeIdx, workToCubeIdx, slTwistCochain, w4] at hij ⊢
  exact hij

private theorem reach4_skew_13_4 :
    DyadicSkewReach (CompressedGen (slTwistCochain 4)) (w4 13) (w4 4) := by
  obtain ⟨_, h5_12, _, _, _, _, _, _, _, hS4_5, _, _, _, _⟩ := reach4_core_edges
  dsimp only [DyadicSkewReach]
  have hc0 : DyadicLieSpan (CompressedGen (slTwistCochain 4))
      (matComm (compressedL (slTwistCochain 4) (⟨3, by decide⟩ : Fin 4)) (elemSym (w4 4) (w4 5))) :=
    DyadicLieSpan.comm (DyadicLieSpan.of_gen (CompressedGen.left (⟨3, by decide⟩ : Fin 4))) hS4_5
  have hc : DyadicLieSpan (CompressedGen (slTwistCochain 4))
      (matAdd (matSmul (-1) (elemSkew (w4 5) (w4 12))) (elemSkew (w4 13) (w4 4))) := by
    rw [← comm_L3_sym4_5_eq]; exact hc0
  have hsum := DyadicLieSpan.add h5_12 hc
  have heq : matAdd (elemSkew (w4 5) (w4 12))
      (matAdd (matSmul (-1) (elemSkew (w4 5) (w4 12))) (elemSkew (w4 13) (w4 4))) =
      elemSkew (w4 13) (w4 4) := by
    funext i j; dsimp only [matAdd, matSmul]; omega
  have hres : DyadicLieSpan (CompressedGen (slTwistCochain 4)) (elemSkew (w4 13) (w4 4)) := by
    rw [← heq]; exact hsum
  exact hres

-- === [RANKJUMP-BLOCK 27-3E-1A-3A START: Микро-лемма коммутатора [S_{4,6}, A_{5,6}]] ===

private theorem comm_sym46_skew56_eq :
    matComm (elemSym (w4 4) (w4 6)) (elemSkew (w4 5) (w4 6)) =
      matSmul (-1) (elemSym (w4 4) (w4 5)) := by
  have h14 : ∀ (i j : Fin 14),
      matComm (elemSym ⟨4, by decide⟩ ⟨6, by decide⟩) (elemSkew ⟨5, by decide⟩ ⟨6, by decide⟩) i j =
      matSmul (-1) (elemSym ⟨4, by decide⟩ ⟨5, by decide⟩) i j := by decide
  funext i j; have hij := h14 ⟨i.val, i.isLt⟩ ⟨j.val, j.isLt⟩
  dsimp only [matComm, matSub, matMul, elemSym, elemSkew, matAdd, matSmul, elemE, w4] at hij ⊢; exact hij

-- === [RANKJUMP-BLOCK 27-3E-1A-3B START: Прямой вывод S_{3,6} за 5 строк без обходов] ===

private theorem reach4_sym_3_6 :
    DyadicLieSpan (CompressedGen (slTwistCochain 4)) (elemSym (w4 3) (w4 6)) := by
  obtain ⟨_, _, h12_6, _, hS3_12, _, _, _, _, _, _, _, _, _⟩ := reach4_core_edges
  have hc : DyadicLieSpan (CompressedGen (slTwistCochain 4))
      (matComm (elemSym (w4 3) (w4 12)) (elemSkew (w4 12) (w4 6))) :=
    DyadicLieSpan.comm hS3_12 h12_6
  rw [comm_elemSym_elemSkew (w4 3) (w4 12) (w4 6)
      (w4_ne (by decide : 3 ≠ 12)) (w4_ne (by decide : 3 ≠ 6)) (w4_ne (by decide : 12 ≠ 6))] at hc
  exact hc

-- === [RANKJUMP-BLOCK 27-3E-1B-1A START: Прямой вывод ребра 3 ~ 13 по графу 7.10C-2a] ===

private theorem reach4_skew_3_13 :
    DyadicSkewReach (CompressedGen (slTwistCochain 4)) (w4 3) (w4 13) := by
  obtain ⟨h5_6, _, _, _, _, hS13_6, _, _, _, _, _, _, _, _⟩ := reach4_core_edges
  have hc1 : DyadicLieSpan (CompressedGen (slTwistCochain 4))
      (matComm (compressedL (slTwistCochain 4) (⟨1, by decide⟩ : Fin 4)) (elemSkew (w4 5) (w4 6))) :=
    DyadicLieSpan.comm (DyadicLieSpan.of_gen (CompressedGen.left (⟨1, by decide⟩ : Fin 4))) h5_6
  have h14_1 : ∀ (i j : Fin 14),
      matComm (coreL15 14 (by decide) ⟨1, by decide⟩) (elemSkew ⟨5, by decide⟩ ⟨6, by decide⟩) i j =
      matSub (elemSym ⟨3, by decide⟩ ⟨6, by decide⟩) (elemSym ⟨4, by decide⟩ ⟨5, by decide⟩) i j := by decide
  have heq1 : matComm (compressedL (slTwistCochain 4) (⟨1, by decide⟩ : Fin 4)) (elemSkew (w4 5) (w4 6)) =
      matSub (elemSym (w4 3) (w4 6)) (elemSym (w4 4) (w4 5)) := by
    funext i j; have hij := h14_1 ⟨i.val, i.isLt⟩ ⟨j.val, j.isLt⟩
    dsimp only [matComm, matSub, matMul, compressedL, coreL15, elemSym, elemSkew, matAdd, elemE,
      basisCubeIdx, workToCubeIdx, slTwistCochain, w4] at hij ⊢; exact hij
  have hc1' : DyadicLieSpan (CompressedGen (slTwistCochain 4))
      (matSub (elemSym (w4 3) (w4 6)) (elemSym (w4 4) (w4 5))) := by
    rw [← heq1]; exact hc1
  have hc2 : DyadicLieSpan (CompressedGen (slTwistCochain 4))
      (matComm (matSub (elemSym (w4 3) (w4 6)) (elemSym (w4 4) (w4 5))) (elemSym (w4 13) (w4 6))) :=
    DyadicLieSpan.comm hc1' hS13_6
  have h14_2 : ∀ (i j : Fin 14),
      matComm (matSub (elemSym ⟨3, by decide⟩ ⟨6, by decide⟩) (elemSym ⟨4, by decide⟩ ⟨5, by decide⟩))
        (elemSym ⟨13, by decide⟩ ⟨6, by decide⟩) i j =
      elemSkew ⟨3, by decide⟩ ⟨13, by decide⟩ i j := by decide
  have heq2 : matComm (matSub (elemSym (w4 3) (w4 6)) (elemSym (w4 4) (w4 5))) (elemSym (w4 13) (w4 6)) =
      elemSkew (w4 3) (w4 13) := by
    funext i j; have hij := h14_2 ⟨i.val, i.isLt⟩ ⟨j.val, j.isLt⟩
    dsimp only [matComm, matSub, matMul, elemSym, elemSkew, matAdd, elemE, w4] at hij ⊢; exact hij
  dsimp only [DyadicSkewReach]
  rw [← heq2]; exact hc2

-- === [RANKJUMP-BLOCK 27-3E-1B-1C-1 START: Ребро 1 ~ 13 через L_2 и S_{13,6}] ===

private theorem reach4_skew_1_13 :
    DyadicSkewReach (CompressedGen (slTwistCochain 4)) (w4 1) (w4 13) := by
  obtain ⟨h5_6, _, _, _, _, hS13_6, _, _, _, _, _, _, _, _⟩ := reach4_core_edges
  have hc1 : DyadicLieSpan (CompressedGen (slTwistCochain 4))
      (matComm (compressedL (slTwistCochain 4) (⟨2, by decide⟩ : Fin 4)) (elemSkew (w4 5) (w4 6))) :=
    DyadicLieSpan.comm (DyadicLieSpan.of_gen (CompressedGen.left (⟨2, by decide⟩ : Fin 4))) h5_6
  have h14_1 : ∀ (i j : Fin 14),
      matComm (coreL15 14 (by decide) ⟨2, by decide⟩) (elemSkew ⟨5, by decide⟩ ⟨6, by decide⟩) i j =
      matSub (elemSym ⟨1, by decide⟩ ⟨6, by decide⟩) (elemSym ⟨2, by decide⟩ ⟨5, by decide⟩) i j := by decide
  have heq1 : matComm (compressedL (slTwistCochain 4) (⟨2, by decide⟩ : Fin 4)) (elemSkew (w4 5) (w4 6)) =
      matSub (elemSym (w4 1) (w4 6)) (elemSym (w4 2) (w4 5)) := by
    funext i j; have hij := h14_1 ⟨i.val, i.isLt⟩ ⟨j.val, j.isLt⟩
    dsimp only [matComm, matSub, matMul, compressedL, coreL15, elemSym, elemSkew, matAdd, elemE,
      basisCubeIdx, workToCubeIdx, slTwistCochain, w4] at hij ⊢; exact hij
  rw [heq1] at hc1
  have hS13_6' : DyadicLieSpan (CompressedGen (slTwistCochain 4)) (elemSym (w4 13) (w4 6)) := hS13_6
  have hc2 := DyadicLieSpan.comm hc1 hS13_6'
  have hdisj : matComm (elemSym (w4 2) (w4 5)) (elemSym (w4 13) (w4 6)) = fun _ _ => (0 : Int) := by
    dsimp only [matComm, elemSym]
    rw [matMul_add_left (elemE (w4 2) (w4 5)) (elemE (w4 5) (w4 2)),
        matMul_add_right (elemE (w4 2) (w4 5)), matMul_add_right (elemE (w4 5) (w4 2)),
        matMul_add_left (elemE (w4 13) (w4 6)) (elemE (w4 6) (w4 13)),
        matMul_add_right (elemE (w4 13) (w4 6)), matMul_add_right (elemE (w4 6) (w4 13)),
        matMul_elemE_ne (w4 2) (w4 5) (w4 13) (w4 6) (w4_ne (by decide : 5 ≠ 13)),
        matMul_elemE_ne (w4 2) (w4 5) (w4 6) (w4 13) (w4_ne (by decide : 5 ≠ 6)),
        matMul_elemE_ne (w4 5) (w4 2) (w4 13) (w4 6) (w4_ne (by decide : 2 ≠ 13)),
        matMul_elemE_ne (w4 5) (w4 2) (w4 6) (w4 13) (w4_ne (by decide : 2 ≠ 6)),
        matMul_elemE_ne (w4 13) (w4 6) (w4 2) (w4 5) (w4_ne (by decide : 6 ≠ 2)),
        matMul_elemE_ne (w4 13) (w4 6) (w4 5) (w4 2) (w4_ne (by decide : 6 ≠ 5)),
        matMul_elemE_ne (w4 6) (w4 13) (w4 2) (w4 5) (w4_ne (by decide : 13 ≠ 2)),
        matMul_elemE_ne (w4 6) (w4 13) (w4 5) (w4 2) (w4_ne (by decide : 13 ≠ 5))]
    funext i j; dsimp only [matAdd, matSub]; omega
  rw [matComm_sub_left_24c, elemSym_symm (w4 13) (w4 6),
      comm_elemSym_chain (w4 1) (w4 6) (w4 13)
        (w4_ne (by decide : 1 ≠ 6)) (w4_ne (by decide : 1 ≠ 13)) (w4_ne (by decide : 6 ≠ 13)),
      elemSym_symm (w4 6) (w4 13), hdisj] at hc2
  have hsub0 : matSub (elemSkew (w4 1) (w4 13)) (fun _ _ => (0 : Int)) = elemSkew (w4 1) (w4 13) := by
    funext i j; dsimp only [matSub]; omega
  dsimp only [DyadicSkewReach]; rwa [hsub0] at hc2

-- === [RANKJUMP-BLOCK 27-3E-1B-1C-1 END] ===
-- === [RANKJUMP-BLOCK 27-3E-1B-1C-2 START: Ребра 4 ~ 13 и 2 ~ 13 через сдвиг L_0] ===

private theorem reach4_skew_4_13 :
    DyadicSkewReach (CompressedGen (slTwistCochain 4)) (w4 4) (w4 13) := by
  have hc : DyadicLieSpan (CompressedGen (slTwistCochain 4))
      (matComm (compressedL (slTwistCochain 4) (⟨0, by decide⟩ : Fin 4)) (elemSkew (w4 3) (w4 13))) :=
    DyadicLieSpan.comm (DyadicLieSpan.of_gen (CompressedGen.left (⟨0, by decide⟩ : Fin 4))) reach4_skew_3_13
  have h14 : ∀ (i j : Fin 14),
      matComm (coreL15 14 (by decide) ⟨0, by decide⟩) (elemSkew ⟨3, by decide⟩ ⟨13, by decide⟩) i j =
      elemSkew ⟨4, by decide⟩ ⟨13, by decide⟩ i j := by decide
  have heq : matComm (compressedL (slTwistCochain 4) (⟨0, by decide⟩ : Fin 4)) (elemSkew (w4 3) (w4 13)) =
      elemSkew (w4 4) (w4 13) := by
    funext i j; have hij := h14 ⟨i.val, i.isLt⟩ ⟨j.val, j.isLt⟩
    dsimp only [matComm, matSub, matMul, compressedL, coreL15, elemSkew, elemE,
      basisCubeIdx, workToCubeIdx, slTwistCochain, w4] at hij ⊢; exact hij
  dsimp only [DyadicSkewReach]; rw [heq] at hc; exact hc

private theorem reach4_skew_2_13 :
    DyadicSkewReach (CompressedGen (slTwistCochain 4)) (w4 2) (w4 13) := by
  have hc : DyadicLieSpan (CompressedGen (slTwistCochain 4))
      (matComm (compressedL (slTwistCochain 4) (⟨0, by decide⟩ : Fin 4)) (elemSkew (w4 1) (w4 13))) :=
    DyadicLieSpan.comm (DyadicLieSpan.of_gen (CompressedGen.left (⟨0, by decide⟩ : Fin 4))) reach4_skew_1_13
  have h14 : ∀ (i j : Fin 14),
      matComm (coreL15 14 (by decide) ⟨0, by decide⟩) (elemSkew ⟨1, by decide⟩ ⟨13, by decide⟩) i j =
      elemSkew ⟨2, by decide⟩ ⟨13, by decide⟩ i j := by decide
  have heq : matComm (compressedL (slTwistCochain 4) (⟨0, by decide⟩ : Fin 4)) (elemSkew (w4 1) (w4 13)) =
      elemSkew (w4 2) (w4 13) := by
    funext i j; have hij := h14 ⟨i.val, i.isLt⟩ ⟨j.val, j.isLt⟩
    dsimp only [matComm, matSub, matMul, compressedL, coreL15, elemSkew, elemE,
      basisCubeIdx, workToCubeIdx, slTwistCochain, w4] at hij ⊢; exact hij
  dsimp only [DyadicSkewReach]; rw [heq] at hc; exact hc

-- === [RANKJUMP-BLOCK 27-3E-1B-1D-1 START: Рёбра 11 ~ 12 и 9 ~ 10 по схеме 7.10C-2b] ===

private theorem reach4_skew_11_12 :
    DyadicSkewReach (CompressedGen (slTwistCochain 4)) (w4 11) (w4 12) := by
  have h1 : DyadicLieSpan (CompressedGen (slTwistCochain 4))
      (matComm (compressedL (slTwistCochain 4) (⟨1, by decide⟩ : Fin 4)) (elemSkew (w4 1) (w4 13))) :=
    DyadicLieSpan.comm (DyadicLieSpan.of_gen (CompressedGen.left (⟨1, by decide⟩ : Fin 4))) reach4_skew_1_13
  have h14_1 : ∀ (i j : Fin 14),
      matComm (coreL15 14 (by decide) ⟨1, by decide⟩) (elemSkew ⟨1, by decide⟩ ⟨13, by decide⟩) i j =
      matSmul (-1) (elemSym ⟨1, by decide⟩ ⟨11, by decide⟩) i j := by decide
  have heq1 : matComm (compressedL (slTwistCochain 4) (⟨1, by decide⟩ : Fin 4)) (elemSkew (w4 1) (w4 13)) =
      matSmul (-1) (elemSym (w4 1) (w4 11)) := by
    funext i j; have hij := h14_1 ⟨i.val, i.isLt⟩ ⟨j.val, j.isLt⟩
    dsimp only [matComm, matSub, matMul, matSmul, compressedL, coreL15, elemSym, elemSkew, matAdd, elemE,
      basisCubeIdx, workToCubeIdx, slTwistCochain, w4] at hij ⊢; exact hij
  rw [heq1] at h1
  have h1_11 : DyadicLieSpan (CompressedGen (slTwistCochain 4)) (elemSym (w4 1) (w4 11)) := by
    have hneg := DyadicLieSpan.smul (-1) h1
    have hinv : matSmul (-1) (matSmul (-1) (elemSym (w4 1) (w4 11))) = elemSym (w4 1) (w4 11) := by
      funext i j; dsimp only [matSmul]; omega
    rwa [hinv] at hneg
  have h11_13 : DyadicLieSpan (CompressedGen (slTwistCochain 4)) (elemSym (w4 11) (w4 13)) := by
    have hc := DyadicLieSpan.comm h1_11 reach4_skew_1_13
    rw [elemSym_symm (w4 1) (w4 11),
        comm_elemSym_elemSkew (w4 11) (w4 1) (w4 13)
          (w4_ne (by decide : 11 ≠ 1)) (w4_ne (by decide : 11 ≠ 13)) (w4_ne (by decide : 1 ≠ 13))] at hc
    exact hc
  have h2 : DyadicLieSpan (CompressedGen (slTwistCochain 4))
      (matComm (compressedL (slTwistCochain 4) (⟨0, by decide⟩ : Fin 4)) (elemSym (w4 11) (w4 13))) :=
    DyadicLieSpan.comm (DyadicLieSpan.of_gen (CompressedGen.left (⟨0, by decide⟩ : Fin 4))) h11_13
  have h14_2 : ∀ (i j : Fin 14),
      matComm (coreL15 14 (by decide) ⟨0, by decide⟩) (elemSym ⟨11, by decide⟩ ⟨13, by decide⟩) i j =
      elemSym ⟨12, by decide⟩ ⟨13, by decide⟩ i j := by decide
  have heq2 : matComm (compressedL (slTwistCochain 4) (⟨0, by decide⟩ : Fin 4)) (elemSym (w4 11) (w4 13)) =
      elemSym (w4 12) (w4 13) := by
    funext i j; have hij := h14_2 ⟨i.val, i.isLt⟩ ⟨j.val, j.isLt⟩
    dsimp only [matComm, matSub, matMul, compressedL, coreL15, elemSym, matAdd, elemE,
      basisCubeIdx, workToCubeIdx, slTwistCochain, w4] at hij ⊢; exact hij
  rw [heq2] at h2
  have hc := DyadicLieSpan.comm
    (DyadicLieSpan.of_gen (CompressedGen.left (⟨1, by decide⟩ : Fin 4))) h2
  have h14_3 : ∀ (i j : Fin 14),
      matComm (coreL15 14 (by decide) ⟨1, by decide⟩) (elemSym ⟨12, by decide⟩ ⟨13, by decide⟩) i j =
      elemSkew ⟨11, by decide⟩ ⟨12, by decide⟩ i j := by decide
  have heq3 : matComm (compressedL (slTwistCochain 4) (⟨1, by decide⟩ : Fin 4)) (elemSym (w4 12) (w4 13)) =
      elemSkew (w4 11) (w4 12) := by
    funext i j; have hij := h14_3 ⟨i.val, i.isLt⟩ ⟨j.val, j.isLt⟩
    dsimp only [matComm, matSub, matMul, compressedL, coreL15, elemSym, elemSkew, matAdd, elemE,
      basisCubeIdx, workToCubeIdx, slTwistCochain, w4] at hij ⊢; exact hij
  dsimp only [DyadicSkewReach]; rw [heq3] at hc; exact hc

-- === [RANKJUMP-BLOCK 27-3E-1B-1D-2 START: Ребро 9 ~ 10 по схеме 7.10C-2b] ===

private theorem reach4_skew_9_10 :
    DyadicSkewReach (CompressedGen (slTwistCochain 4)) (w4 9) (w4 10) := by
  have h1 : DyadicLieSpan (CompressedGen (slTwistCochain 4))
      (matComm (compressedL (slTwistCochain 4) (⟨2, by decide⟩ : Fin 4)) (elemSkew (w4 3) (w4 13))) :=
    DyadicLieSpan.comm (DyadicLieSpan.of_gen (CompressedGen.left (⟨2, by decide⟩ : Fin 4))) reach4_skew_3_13
  have h14_1 : ∀ (i j : Fin 14),
      matComm (coreL15 14 (by decide) ⟨2, by decide⟩) (elemSkew ⟨3, by decide⟩ ⟨13, by decide⟩) i j =
      matSmul (-1) (elemSym ⟨3, by decide⟩ ⟨9, by decide⟩) i j := by decide
  have heq1 : matComm (compressedL (slTwistCochain 4) (⟨2, by decide⟩ : Fin 4)) (elemSkew (w4 3) (w4 13)) =
      matSmul (-1) (elemSym (w4 3) (w4 9)) := by
    funext i j; have hij := h14_1 ⟨i.val, i.isLt⟩ ⟨j.val, j.isLt⟩
    dsimp only [matComm, matSub, matMul, matSmul, compressedL, coreL15, elemSym, elemSkew, matAdd, elemE,
      basisCubeIdx, workToCubeIdx, slTwistCochain, w4] at hij ⊢; exact hij
  rw [heq1] at h1
  have h3_9 : DyadicLieSpan (CompressedGen (slTwistCochain 4)) (elemSym (w4 3) (w4 9)) := by
    have hneg := DyadicLieSpan.smul (-1) h1
    have hinv : matSmul (-1) (matSmul (-1) (elemSym (w4 3) (w4 9))) = elemSym (w4 3) (w4 9) := by
      funext i j; dsimp only [matSmul]; omega
    rwa [hinv] at hneg
  have h9_13 : DyadicLieSpan (CompressedGen (slTwistCochain 4)) (elemSym (w4 9) (w4 13)) := by
    have hc := DyadicLieSpan.comm h3_9 reach4_skew_3_13
    rw [elemSym_symm (w4 3) (w4 9),
        comm_elemSym_elemSkew (w4 9) (w4 3) (w4 13)
          (w4_ne (by decide : 9 ≠ 3)) (w4_ne (by decide : 9 ≠ 13)) (w4_ne (by decide : 3 ≠ 13))] at hc
    exact hc
  have h2 : DyadicLieSpan (CompressedGen (slTwistCochain 4))
      (matComm (compressedL (slTwistCochain 4) (⟨0, by decide⟩ : Fin 4)) (elemSym (w4 9) (w4 13))) :=
    DyadicLieSpan.comm (DyadicLieSpan.of_gen (CompressedGen.left (⟨0, by decide⟩ : Fin 4))) h9_13
  have h14_2 : ∀ (i j : Fin 14),
      matComm (coreL15 14 (by decide) ⟨0, by decide⟩) (elemSym ⟨9, by decide⟩ ⟨13, by decide⟩) i j =
      elemSym ⟨10, by decide⟩ ⟨13, by decide⟩ i j := by decide
  have heq2 : matComm (compressedL (slTwistCochain 4) (⟨0, by decide⟩ : Fin 4)) (elemSym (w4 9) (w4 13)) =
      elemSym (w4 10) (w4 13) := by
    funext i j; have hij := h14_2 ⟨i.val, i.isLt⟩ ⟨j.val, j.isLt⟩
    dsimp only [matComm, matSub, matMul, compressedL, coreL15, elemSym, matAdd, elemE,
      basisCubeIdx, workToCubeIdx, slTwistCochain, w4] at hij ⊢; exact hij
  rw [heq2] at h2
  have hc := DyadicLieSpan.comm
    (DyadicLieSpan.of_gen (CompressedGen.left (⟨2, by decide⟩ : Fin 4))) h2
  have h14_3 : ∀ (i j : Fin 14),
      matComm (coreL15 14 (by decide) ⟨2, by decide⟩) (elemSym ⟨10, by decide⟩ ⟨13, by decide⟩) i j =
      elemSkew ⟨9, by decide⟩ ⟨10, by decide⟩ i j := by decide
  have heq3 : matComm (compressedL (slTwistCochain 4) (⟨2, by decide⟩ : Fin 4)) (elemSym (w4 10) (w4 13)) =
      elemSkew (w4 9) (w4 10) := by
    funext i j; have hij := h14_3 ⟨i.val, i.isLt⟩ ⟨j.val, j.isLt⟩
    dsimp only [matComm, matSub, matMul, compressedL, coreL15, elemSym, elemSkew, matAdd, elemE,
      basisCubeIdx, workToCubeIdx, slTwistCochain, w4] at hij ⊢; exact hij
  dsimp only [DyadicSkewReach]; rw [heq3] at hc; exact hc

-- === [RANKJUMP-BLOCK 27-3E-1B-1D-3 START: Рёбра 0 ~ 12 и 1 ~ 8 через коммутаторные тождества] ===

private theorem reach4_skew_0_12 :
    DyadicSkewReach (CompressedGen (slTwistCochain 4)) (w4 0) (w4 12) := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, hS2_12⟩ := reach4_core_edges
  have hS2_12' : DyadicLieSpan (CompressedGen (slTwistCochain 4)) (elemSym (w4 2) (w4 12)) := hS2_12
  have hc := DyadicLieSpan.comm
    (DyadicLieSpan.of_gen (CompressedGen.left (⟨1, by decide⟩ : Fin 4))) hS2_12'
  have h14 : ∀ (i j : Fin 14),
      matComm (coreL15 14 (by decide) ⟨1, by decide⟩) (elemSym ⟨2, by decide⟩ ⟨12, by decide⟩) i j =
      elemSkew ⟨0, by decide⟩ ⟨12, by decide⟩ i j := by decide
  have heq : matComm (compressedL (slTwistCochain 4) (⟨1, by decide⟩ : Fin 4)) (elemSym (w4 2) (w4 12)) =
      elemSkew (w4 0) (w4 12) := by
    funext i j; have hij := h14 ⟨i.val, i.isLt⟩ ⟨j.val, j.isLt⟩
    dsimp only [matComm, matSub, matMul, compressedL, coreL15, elemSym, elemSkew, matAdd, elemE,
      basisCubeIdx, workToCubeIdx, slTwistCochain, w4] at hij ⊢; exact hij
  dsimp only [DyadicSkewReach]; rw [heq] at hc; exact hc

private theorem reach4_skew_1_8 :
    DyadicSkewReach (CompressedGen (slTwistCochain 4)) (w4 1) (w4 8) := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, h10_12, hS2_12⟩ := reach4_core_edges
  have hS2_12' : DyadicLieSpan (CompressedGen (slTwistCochain 4)) (elemSym (w4 2) (w4 12)) := hS2_12
  have h10_12' : DyadicSkewReach (CompressedGen (slTwistCochain 4)) (w4 10) (w4 12) := h10_12
  have hS12_13 : DyadicLieSpan (CompressedGen (slTwistCochain 4)) (elemSym (w4 12) (w4 13)) := by
    have hc := DyadicLieSpan.comm hS2_12' reach4_skew_2_13
    rw [elemSym_symm (w4 2) (w4 12),
        comm_elemSym_elemSkew (w4 12) (w4 2) (w4 13)
          (w4_ne (by decide : 12 ≠ 2)) (w4_ne (by decide : 12 ≠ 13)) (w4_ne (by decide : 2 ≠ 13))] at hc
    exact hc
  have hS10_13 : DyadicLieSpan (CompressedGen (slTwistCochain 4)) (elemSym (w4 10) (w4 13)) := by
    have hc := DyadicLieSpan.comm hS12_13 (dyadic_reach_symm h10_12')
    rw [elemSym_symm (w4 12) (w4 13),
        comm_elemSym_elemSkew (w4 13) (w4 12) (w4 10)
          (w4_ne (by decide : 13 ≠ 12)) (w4_ne (by decide : 13 ≠ 10)) (w4_ne (by decide : 12 ≠ 10)),
        elemSym_symm] at hc
    exact hc
  have hS1_10 : DyadicLieSpan (CompressedGen (slTwistCochain 4)) (elemSym (w4 1) (w4 10)) := by
    have hc := DyadicLieSpan.comm hS10_13 (dyadic_reach_symm reach4_skew_1_13)
    rw [comm_elemSym_elemSkew (w4 10) (w4 13) (w4 1)
          (w4_ne (by decide : 10 ≠ 13)) (w4_ne (by decide : 10 ≠ 1)) (w4_ne (by decide : 13 ≠ 1)),
        elemSym_symm] at hc
    exact hc
  have hc := DyadicLieSpan.comm
    (DyadicLieSpan.of_gen (CompressedGen.left (⟨1, by decide⟩ : Fin 4))) hS1_10
  have h14 : ∀ (i j : Fin 14),
      matComm (coreL15 14 (by decide) ⟨1, by decide⟩) (elemSym ⟨1, by decide⟩ ⟨10, by decide⟩) i j =
      matSmul (-1) (elemSkew ⟨1, by decide⟩ ⟨8, by decide⟩) i j := by decide
  have heq : matComm (compressedL (slTwistCochain 4) (⟨1, by decide⟩ : Fin 4)) (elemSym (w4 1) (w4 10)) =
      matSmul (-1) (elemSkew (w4 1) (w4 8)) := by
    funext i j; have hij := h14 ⟨i.val, i.isLt⟩ ⟨j.val, j.isLt⟩
    dsimp only [matComm, matSub, matMul, matSmul, compressedL, coreL15, elemSym, elemSkew, matAdd, elemE,
      basisCubeIdx, workToCubeIdx, slTwistCochain, w4] at hij ⊢; exact hij
  rw [heq] at hc
  have hneg := DyadicLieSpan.smul (-1) hc
  have hinv : matSmul (-1) (matSmul (-1) (elemSkew (w4 1) (w4 8))) = elemSkew (w4 1) (w4 8) := by
    funext i j; dsimp only [matSmul]; omega
  dsimp only [DyadicSkewReach]; rwa [hinv] at hneg

-- === [RANKJUMP-BLOCK 27-3E-1B-2A START: Мостовое ребро 4 ~ 12 через полюсные сдвиги L_0(A_{3,13}) и L_0(S_{13,6})] ===

private theorem comm_L0_skew3_13_eq :
    matComm (compressedL (slTwistCochain 4) (⟨0, by decide⟩ : Fin 4)) (elemSkew (w4 3) (w4 13)) =
      elemSkew (w4 4) (w4 13) := by
  have h14 : ∀ (i j : Fin 14),
      matComm (coreL15 14 (by decide) ⟨0, by decide⟩) (elemSkew ⟨3, by decide⟩ ⟨13, by decide⟩) i j =
      elemSkew ⟨4, by decide⟩ ⟨13, by decide⟩ i j := by decide
  funext i j
  have hij := h14 ⟨i.val, i.isLt⟩ ⟨j.val, j.isLt⟩
  dsimp only [matComm, matSub, matMul, compressedL, coreL15, elemSkew, elemE,
    basisCubeIdx, workToCubeIdx, slTwistCochain, w4] at hij ⊢
  exact hij

private theorem comm_L0_sym13_6_eq :
    matComm (compressedL (slTwistCochain 4) (⟨0, by decide⟩ : Fin 4)) (elemSym (w4 13) (w4 6)) =
      elemSkew (w4 5) (w4 13) := by
  have h14 : ∀ (i j : Fin 14),
      matComm (coreL15 14 (by decide) ⟨0, by decide⟩) (elemSym ⟨13, by decide⟩ ⟨6, by decide⟩) i j =
      elemSkew ⟨5, by decide⟩ ⟨13, by decide⟩ i j := by decide
  funext i j
  have hij := h14 ⟨i.val, i.isLt⟩ ⟨j.val, j.isLt⟩
  dsimp only [matComm, matSub, matMul, compressedL, coreL15, elemSym, elemSkew, matAdd, elemE,
    basisCubeIdx, workToCubeIdx, slTwistCochain, w4] at hij ⊢
  exact hij

private theorem reach4_skew_4_12 :
    DyadicSkewReach (CompressedGen (slTwistCochain 4)) (w4 4) (w4 12) := by
  obtain ⟨_, h5_12, _, _, _, hS13_6, _, _, _, _, _, _, _, _⟩ := reach4_core_edges
  have hA5_12 : DyadicLieSpan (CompressedGen (slTwistCochain 4)) (elemSkew (w4 5) (w4 12)) := h5_12
  have hS13_6' : DyadicLieSpan (CompressedGen (slTwistCochain 4)) (elemSym (w4 13) (w4 6)) := hS13_6
  have hA3_13 : DyadicLieSpan (CompressedGen (slTwistCochain 4)) (elemSkew (w4 3) (w4 13)) := reach4_skew_3_13
  have hL0 : DyadicLieSpan (CompressedGen (slTwistCochain 4))
      (compressedL (slTwistCochain 4) (⟨0, by decide⟩ : Fin 4)) :=
    DyadicLieSpan.of_gen (CompressedGen.left (⟨0, by decide⟩ : Fin 4))
  have hA4_13 : DyadicLieSpan (CompressedGen (slTwistCochain 4)) (elemSkew (w4 4) (w4 13)) := by
    have hc := DyadicLieSpan.comm hL0 hA3_13
    rwa [comm_L0_skew3_13_eq] at hc
  have hA13_5 : DyadicLieSpan (CompressedGen (slTwistCochain 4)) (elemSkew (w4 13) (w4 5)) := by
    have hc := DyadicLieSpan.comm hL0 hS13_6'
    rw [comm_L0_sym13_6_eq] at hc
    exact dyadic_reach_symm hc
  have hA4_5 : DyadicLieSpan (CompressedGen (slTwistCochain 4)) (elemSkew (w4 4) (w4 5)) := by
    have hc := DyadicLieSpan.comm hA4_13 hA13_5
    rwa [comm_elemSkew_chain (w4 4) (w4 13) (w4 5)
      (w4_ne (by decide : 4 ≠ 13)) (w4_ne (by decide : 4 ≠ 5)) (w4_ne (by decide : 13 ≠ 5))] at hc
  have hres := DyadicLieSpan.comm hA4_5 hA5_12
  dsimp only [DyadicSkewReach]
  rwa [comm_elemSkew_chain (w4 4) (w4 5) (w4 12)
    (w4_ne (by decide : 4 ≠ 5)) (w4_ne (by decide : 4 ≠ 12)) (w4_ne (by decide : 5 ≠ 12))] at hres

-- === [RANKJUMP-BLOCK 27-3E-1B-2A END] ===
