/-
  Standalone Lean 4.36.0 Kernel-Verified Disproof of Rotgé & Tenenbaum (2026)
  (arXiv:2602.02349 / google-deepmind/formal-conjectures:
   `Arxiv.«2602.02349».minimum_surface_box_unique`)

  Counterexample (dimension k = 3):
    n = 218877193308559788381 = 3 * 19 * 71 * 109 * 131 * 457 * 661 * 3541^2
    Box 1 = (4776809, 6525503, 7021803)
    Box 2 = (4854711, 6147961, 7333411)
    Common half-surface area = 110533689768463 (strict global minimum over all 384 divisors).

  Zero `sorry`, zero `native_decide`, standard axioms only.
-/

set_option maxHeartbeats 2000000
set_option maxRecDepth 200000

namespace RotgeTenenbaum2026Disproof

def halfSurface3 (a b c : Nat) : Nat := a * b + b * c + c * a

def IsAdmissible3 (n a b c : Nat) : Prop :=
  0 < a ∧ a ≤ b ∧ b ≤ c ∧ a * b * c = n

def IsMinimizer3 (n a b c : Nat) : Prop :=
  IsAdmissible3 n a b c ∧
    ∀ x y z : Nat, IsAdmissible3 n x y z → halfSurface3 a b c ≤ halfSurface3 x y z

def UniqueMinBox3 : Prop :=
  ∀ n : Nat, 1 ≤ n →
    ∀ a₁ b₁ c₁ a₂ b₂ c₂ : Nat,
      IsMinimizer3 n a₁ b₁ c₁ → IsMinimizer3 n a₂ b₂ c₂ →
        a₁ = a₂ ∧ b₁ = b₂ ∧ c₁ = c₂

-- Soundness of bounded trial-division primality check (Init/Std only)
def noDivBelow (p : Nat) : Nat → Bool
  | 0 => true
  | 1 => true
  | d + 2 => (p % (d + 2) != 0) && noDivBelow p (d + 1)

def isPrimeBound (p bound : Nat) : Bool :=
  (p ≥ 2) && (bound * bound ≥ p) && (bound < p) && noDivBelow p bound

theorem noDivBelow_sound {p k d : Nat} (h : noDivBelow p k = true)
    (hd2 : 2 ≤ d) (hdk : d ≤ k) : p % d ≠ 0 := by
  induction k with
  | zero => omega
  | succ k ih =>
    cases k with
    | zero => omega
    | succ k' =>
      simp only [noDivBelow, Bool.and_eq_true, bne_iff_ne] at h
      by_cases heq : d = k' + 2
      · rw [heq]; exact h.1
      · exact ih h.2 (by omega)

/-- Every divisor d of p is 1 or p when `isPrimeBound p bound = true`. -/
theorem prime_of_isPrimeBound {p bound : Nat} (hp : isPrimeBound p bound = true) :
    2 ≤ p ∧ ∀ d : Nat, d ∣ p → d = 1 ∨ d = p := by
  simp only [isPrimeBound, Bool.and_eq_true, decide_eq_true_eq] at hp
  obtain ⟨⟨⟨hp2, hsq⟩, hlt⟩, hnd⟩ := hp
  refine ⟨hp2, fun d ⟨q, hq⟩ => ?_⟩
  by_cases hd0 : d = 0
  · subst hd0; simp at hq; omega
  by_cases hd1 : d = 1
  · exact Or.inl hd1
  by_cases hdp : d = p
  · exact Or.inr hdp
  have hq0 : q ≠ 0 := by intro h0; subst h0; simp at hq; omega
  have hq1 : q ≠ 1 := by intro h1; subst h1; simp at hq; exact hdp hq.symm
  have hd_ge2 : 2 ≤ d := by omega
  have hq_ge2 : 2 ≤ q := by omega
  by_cases hdb : d ≤ bound
  · have hmod : p % d = 0 := by rw [hq]; exact Nat.mul_mod_right d q
    exact absurd hmod (noDivBelow_sound hnd hd_ge2 hdb)
  · have hqb : q ≤ bound := Nat.le_of_not_lt fun hgt => by
      have h1 : bound + 1 ≤ d := by omega
      have h2 : bound + 1 ≤ q := by omega
      have hmul : (bound + 1) * (bound + 1) ≤ d * q := Nat.mul_le_mul h1 h2
      have hgt_sq : bound * bound < (bound + 1) * (bound + 1) := by
        have : (bound + 1) * (bound + 1) = bound * bound + 2 * bound + 1 := by
          rw [Nat.mul_add, Nat.add_mul, Nat.add_mul]; omega
        omega
      omega
    have hmod : p % q = 0 := by rw [hq, Nat.mul_comm]; exact Nat.mul_mod_right q d
    exact absurd hmod (noDivBelow_sound hnd hq_ge2 hqb)

/-- Euclid's lemma for our standalone prime predicate. -/
theorem prime_dvd_mul {p a b : Nat} (hp : 2 ≤ p ∧ ∀ d, d ∣ p → d = 1 ∨ d = p)
    (h : p ∣ a * b) : p ∣ a ∨ p ∣ b := by
  have hg := hp.2 (Nat.gcd p a) (Nat.gcd_dvd_left p a)
  rcases hg with h1 | h2
  · right
    have hcop : Nat.Coprime p a := h1
    exact hcop.dvd_of_dvd_mul_left h
  · left
    rw [← h2]
    exact Nat.gcd_dvd_right p a

/-- Divisor decomposition for `d ∣ p * m` when `p` is prime. -/
theorem dvd_prime_mul {p m d : Nat} (hp : 2 ≤ p ∧ ∀ x, x ∣ p → x = 1 ∨ x = p)
    (h : d ∣ p * m) : d ∣ m ∨ ∃ d', d = p * d' ∧ d' ∣ m := by
  obtain ⟨k, hk⟩ := h
  have hpk : p ∣ d * k := ⟨m, hk.symm⟩
  rcases prime_dvd_mul hp hpk with ⟨d', hd'⟩ | ⟨k', hk'⟩
  · right
    refine ⟨d', hd', ⟨k, ?_⟩⟩
    have hp0 : 0 < p := by omega
    have : p * m = p * (d' * k) := by rw [hk, hd', Nat.mul_assoc]
    exact Nat.eq_of_mul_eq_mul_left hp0 this
  · left
    refine ⟨k', ?_⟩
    have hp0 : 0 < p := by omega
    have : p * m = p * (d * k') := by rw [hk, hk', Nat.mul_left_comm]
    exact Nat.eq_of_mul_eq_mul_left hp0 this

/-- Step helper to build the complete divisor list from a list of primes. -/
def mulDivs (p : Nat) (ds : List Nat) : List Nat :=
  ds ++ ds.map (p * ·)

theorem mem_mulDivs_of_dvd {p m d : Nat} {ds : List Nat}
    (hp : 2 ≤ p ∧ ∀ x, x ∣ p → x = 1 ∨ x = p)
    (hds : ∀ x, x ∣ m → x ∈ ds) (hd : d ∣ p * m) : d ∈ mulDivs p ds := by
  rw [mulDivs, List.mem_append]
  rcases dvd_prime_mul hp hd with hm | ⟨d', rfl, hm⟩
  · exact Or.inl (hds d hm)
  · exact Or.inr (List.mem_map.mpr ⟨d', hds d' hm, rfl⟩)

-- Exact counterexample parameters
def N : Nat := 218877193308559788381
def B1a : Nat := 4776809
def B1b : Nat := 6525503
def B1c : Nat := 7021803
def B2a : Nat := 4854711
def B2b : Nat := 6147961
def B2c : Nat := 7333411
def HS : Nat := 110533689768463

-- Prime certificates (bounds: sqrt(3541) < 60, etc.)
theorem p3    : 2 ≤ 3    ∧ ∀ d, d ∣ 3    → d = 1 ∨ d = 3    := prime_of_isPrimeBound (bound := 2)  (by decide)
theorem p19   : 2 ≤ 19   ∧ ∀ d, d ∣ 19   → d = 1 ∨ d = 19   := prime_of_isPrimeBound (bound := 5)  (by decide)
theorem p71   : 2 ≤ 71   ∧ ∀ d, d ∣ 71   → d = 1 ∨ d = 71   := prime_of_isPrimeBound (bound := 9)  (by decide)
theorem p109  : 2 ≤ 109  ∧ ∀ d, d ∣ 109  → d = 1 ∨ d = 109  := prime_of_isPrimeBound (bound := 11) (by decide)
theorem p131  : 2 ≤ 131  ∧ ∀ d, d ∣ 131  → d = 1 ∨ d = 131  := prime_of_isPrimeBound (bound := 12) (by decide)
theorem p457  : 2 ≤ 457  ∧ ∀ d, d ∣ 457  → d = 1 ∨ d = 457  := prime_of_isPrimeBound (bound := 22) (by decide)
theorem p661  : 2 ≤ 661  ∧ ∀ d, d ∣ 661  → d = 1 ∨ d = 661  := prime_of_isPrimeBound (bound := 26) (by decide)
theorem p3541 : 2 ≤ 3541 ∧ ∀ d, d ∣ 3541 → d = 1 ∨ d = 3541 := prime_of_isPrimeBound (bound := 60) (by decide)

-- Exact 384-element divisor list of N (no duplicates, no quadratic eraseDups!):
-- Base list for 3541^2 is [1, 3541, 12538681]
def base3541Sq : List Nat := [1, 3541, 3541 * 3541]

theorem dvd_3541Sq_mem {d : Nat} (hd : d ∣ 3541 * (3541 * 1)) : d ∈ base3541Sq := by
  rcases dvd_prime_mul p3541 hd with h1 | ⟨d', rfl, h1⟩
  · rcases dvd_prime_mul p3541 h1 with h2 | ⟨d'', rfl, h2⟩
    · have h := Nat.dvd_one.mp h2; subst h; decide
    · have h := Nat.dvd_one.mp h2; subst h; decide
  · rcases dvd_prime_mul p3541 h1 with h2 | ⟨d'', rfl, h2⟩
    · have h := Nat.dvd_one.mp h2; subst h; decide
    · have h := Nat.dvd_one.mp h2; subst h; decide

def allDivsN : List Nat :=
  mulDivs 3 (mulDivs 19 (mulDivs 71 (mulDivs 109 (mulDivs 131
    (mulDivs 457 (mulDivs 661 base3541Sq))))))

theorem dvd_N_mem_allDivsN {d : Nat} (hd : d ∣ N) : d ∈ allDivsN := by
  have hN : N = 3 * (19 * (71 * (109 * (131 * (457 * (661 * (3541 * (3541 * 1)))))))) := by decide
  rw [hN] at hd
  apply mem_mulDivs_of_dvd p3 _ hd
  intro x hx; apply mem_mulDivs_of_dvd p19 _ hx
  intro x hx; apply mem_mulDivs_of_dvd p71 _ hx
  intro x hx; apply mem_mulDivs_of_dvd p109 _ hx
  intro x hx; apply mem_mulDivs_of_dvd p131 _ hx
  intro x hx; apply mem_mulDivs_of_dvd p457 _ hx
  intro x hx; apply mem_mulDivs_of_dvd p661 _ hx
  intro x hx; exact dvd_3541Sq_mem hx

-- Filter x^3 ≤ N (~130 divisors) and y^2 ≤ N (~192 divisors) for ultra-fast kernel `decide`!
def smallDivsX : List Nat := allDivsN.filter (fun x => x * x * x ≤ N)
def smallDivsY : List Nat := allDivsN.filter (fun y => y * y ≤ N)

def checkAllBoxes : Bool :=
  smallDivsX.all fun x =>
    smallDivsY.all fun y =>
      if x ≤ y && N % (x * y) == 0 then
        let z := N / (x * y)
        if y ≤ z then HS ≤ halfSurface3 x y z else true
      else true

theorem checkAllBoxes_true : checkAllBoxes = true := by decide

theorem lower_bound_all_boxes {x y z : Nat} (hadm : IsAdmissible3 N x y z) :
    HS ≤ halfSurface3 x y z := by
  obtain ⟨hx0, hxy, hyz, hprod⟩ := hadm
  have hx_dvd : x ∣ N := ⟨y * z, by rw [← hprod, Nat.mul_assoc]⟩
  have hy_dvd : y ∣ N := ⟨x * z, by rw [← hprod, Nat.mul_comm x y, Nat.mul_assoc]⟩
  have hx3 : x * x * x ≤ N := by
    have h1 : x * x ≤ x * y := Nat.mul_le_mul_left x hxy
    have h2 : x * x * x ≤ x * y * z := Nat.mul_le_mul h1 (Nat.le_trans hxy hyz)
    omega
  have hy2 : y * y ≤ N := by
    have h1 : 1 * (y * y) ≤ x * (y * z) := Nat.mul_le_mul hx0 (Nat.mul_le_mul_left y hyz)
    rw [Nat.one_mul, ← Nat.mul_assoc, hprod] at h1
    exact h1
  have hx_mem : x ∈ smallDivsX := by
    simp only [smallDivsX, List.mem_filter, decide_eq_true_eq]
    exact ⟨dvd_N_mem_allDivsN hx_dvd, hx3⟩
  have hy_mem : y ∈ smallDivsY := by
    simp only [smallDivsY, List.mem_filter, decide_eq_true_eq]
    exact ⟨dvd_N_mem_allDivsN hy_dvd, hy2⟩
  have hall := List.all_eq_true.mp checkAllBoxes_true x hx_mem
  have hall2 := List.all_eq_true.mp hall y hy_mem
  have hxy_pos : 0 < x * y := Nat.mul_pos hx0 (Nat.lt_of_lt_of_le hx0 hxy)
  have hmod : N % (x * y) = 0 := by rw [← hprod]; exact Nat.mul_mod_right (x * y) z
  have hdiv : N / (x * y) = z := by rw [← hprod]; exact Nat.mul_div_cancel_left z hxy_pos
  simp only [hxy, hmod, hdiv, hyz, decide_true, Bool.and_self, ite_true, beq_self_eq_true] at hall2
  exact of_decide_eq_true hall2

theorem box1_is_minimizer : IsMinimizer3 N B1a B1b B1c := by
  refine ⟨⟨by decide, by decide, by decide, by decide⟩, fun x y z hadm => ?_⟩
  have hhs : halfSurface3 B1a B1b B1c = HS := by decide
  rw [hhs]
  exact lower_bound_all_boxes hadm

theorem box2_is_minimizer : IsMinimizer3 N B2a B2b B2c := by
  refine ⟨⟨by decide, by decide, by decide, by decide⟩, fun x y z hadm => ?_⟩
  have hhs : halfSurface3 B2a B2b B2c = HS := by decide
  rw [hhs]
  exact lower_bound_all_boxes hadm

/-- Disproof of Rotgé & Tenenbaum's 2026 uniqueness conjecture in dimension k = 3. -/
theorem disproof_rotge_tenenbaum_2026 : ¬ UniqueMinBox3 := by
  intro huniq
  have heq := huniq N (by decide) B1a B1b B1c B2a B2b B2c box1_is_minimizer box2_is_minimizer
  have hne : B1a ≠ B2a := by decide
  exact hne heq.1

#print axioms disproof_rotge_tenenbaum_2026

end RotgeTenenbaum2026Disproof
