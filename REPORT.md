# One stop or two? Equivalence of stoppable decimal generators in Lean 4

Technical report · v0.1.0 · dingxiaqi · Research preview without external peer review

## 中文简介

让一个程序不断生成零，按下停止键时才补上尾巴。例如尾巴是 123，依次停止可以看到 0.123、0.0123、0.00123。能否只看有限次停止结果，就确定以后每次的完整输出都相同？

答案取决于允许的运算。原始输入在任一已知时刻停止一次就够。允许整数倍和合并后，可能恰好在你选的那一拍相同。任意两个不同的共同停止时刻足够判等。这里保留输出的位数，0.1 与 0.10 数值相同，输出不同。结论限定于下述同步线性模型，无法据此还原程序历史或判断任意程序是否相等。

本报告、Lean 证明、测试和模拟审查由 AI 深度参与完成，尚未经过独立人工同行评审。欢迎提供反例和复现反馈。

## 1. Observation model

A generator stores an integer $I$, a rational $S$ and a natural width $W$. The validity proof requires $10^W S$ to be an integer. Stopping at tick $n$ yields a signed decimal frame with value and fractional digit count

$$v(n)=I+S/10^n,\qquad L(n)=W+n.$$

A frame stores a sign bit, a natural whole part and a list of decimal digits. Comparison includes trailing zeros. Input spelling, leading zeros in the integer part and execution history are outside the observation. A paired stop compares two fresh runs at the same known tick. Every bound below counts paired stops at predetermined times, excluding prefix queries and access to the stored parameters.

The signed renderer may wait before committing a prefix. Once $|S|<10^d$, the oriented moving term fits in a suffix of width $W+d$. A negative oriented term borrows one unit and leaves repeated nines. For example $1-0.123/10^2=0.99877$ has committed prefix 0.99 and suffix 877. [Online.extend](Hyper/Online.lean) shows that a committed prefix extends to each later stopped frame. The wait is sufficient, with no claim of optimal latency.

**Why parsing alone fails.** The two raw frames for positive and negative zero at the same width parse identically. [SignProof.sign](Hyper/SignProof.lean) excludes negative zero for actual outputs. Equal parsed values with equal signs give equal integer parts because both fractions are in $[0,1)$. Equal lengths then give a common denominator and unique digit lists. Thus at any common tick two generated frames coincide exactly when their values and initial widths agree. See [Decision.canonical and observe](Hyper/Decision.lean).

## 2. Where the second stop becomes necessary

**Ordinary inputs.** For $0\le S<1$, taking the floor of $v(k)$ gives $I$. Multiplying the remainder by $10^k$ recovers $S$. Subtracting $k$ from the observed length gives $W$. One stop determines the record, including when the suffix is zero. See [Review.raw](Hyper/ReviewWitness.lean).

**Closure under integer scaling and addition.** For a known integer $s$, define

$$M_s(x,y)=(I_x+sI_y, S_x+sS_y, \max(W_x,W_y)).$$

The larger width preserves decimal validity. Scaling can make $S$ arbitrarily large. Fix any proposed tick $k$. Merge a width-zero zero with the generator 0.1 using multiplier $10^{k+1}$. Compare the result with the generator 1.0. Both have width one. Their values at tick $n$ are $10^k/10^n$ and $1$. They agree exactly at $k$. At $k=2$ the runs give

| Tick | Scaled 0.1 | Constant 1.0 |
|---:|---:|---:|
| 0 | 100.0 | 1.0 |
| 1 | 10.00 | 1.00 |
| 2 | 1.000 | 1.000 |
| 3 | 0.1000 | 1.0000 |

At the chosen tick a judge receives exactly the same ordered pair of frames for this pair and for two copies of the constant. Correct answers differ, defeating every Boolean judge of these two frames. The example uses only input and merge. A width-zero record with nonzero moving term would satisfy grid validity for integral moving terms but could never arise from these constructors. See [Review.hit, reachable and impossible](Hyper/ReviewWitness.lean).

**Upper bound.** Equality at two distinct ticks $i,j$ yields $10^i\Delta I=-\Delta S=10^j\Delta I$. Hence $\Delta I=\Delta S=0$. Either frame comparison recovers width. [Decision.any_two](Hyper/Decision.lean) proves equality of the records. The bound concerns observations, not the work of reading arbitrarily long digit lists.

## 3. Substitution inside a program

A context has one hole. Starting from that hole, repeatedly merge the current expression with a closed generator on either side. Each merge has access to full parameters and shares a clock. Observations are the optional prefix or the stopped frame at any tick. Quantification over these static queries does not model arbitrary interactive programs.

Starting with gain $g=1$ and padding $p=0$, take the maximum of $p$ with every sibling width. Multiply $g$ by the integer multiplier whenever the hole lies on the right. Induction gives an output difference of $g(v_x(n)-v_y(n))$ and an output width of $\max(W_x,p)+n$. All observations coincide exactly when both conditions hold.

1. The gain vanishes or both numerical coefficients agree.
2. The padded widths agree.

Indeed all stops determine the plugged record by the two-stop theorem. Equal records produce equal optional prefixes by substitution. See [Context.same_iff and masking](Hyper/Context.lean).

| Context, with zero of width w denoted by z(w) | Tick 0 on 0.1 | Tick 0 on 0.10 | Same at all probes |
|---|---:|---:|---|
| Input | 0.1 | 0.10 | No |
| Input + z(2) | 0.10 | 0.10 | Yes |
| z(0) + 0 × input | 0.0 | 0.00 | No |
| z(2) + 0 × input | 0.00 | 0.00 | Yes |

Zero gain leaves a width test. A single stop suffices and zero stops cannot decide all cases because widths 0 and $p+1$ remain distinguishable. Nonzero gain preserves the collision above and needs two stops uniformly. A context reflects every input distinction exactly when gain is nonzero and padding is zero. With access to state, Context.test needs no stops. [Decision.tests_agree](Hyper/Decision.lean) proves agreement with the two-frame implementation.

## 4. Scope and comparison

[Unified.fidelity](Hyper/Unified.lean) connects the Mathlib hyperreal of the decoded sequence to equality of every numerical stop in this family. Distinct coefficient pairs agree at most once, which cannot suffice for equality along a free ultrafilter. Width must be tracked separately. General sequences can be modified at one tick without changing the hyperreal. Neither executable test requires hyperreal arithmetic.

The numerical difference has a two-dimensional linear representation with transition matrix diag(1, 1/10). The short-witness principle in [Kiefer, Notes on Equivalence and Minimization of Weighted Automata](https://arxiv.org/abs/2009.01217) provides a baseline for testing ticks zero and one. Our focus is the formal connection to signed frames, constructor reachability and contextual width propagation. [BigDecimal](https://docs.oracle.com/en/java/javase/18/docs/api/java.base/java/math/BigDecimal.html) also distinguishes scale. [Bertot](https://arxiv.org/abs/cs/0603117) studies affine computation with coinductive real numbers. The present model assumes known coefficients at merge time. General multiplication introduces a second decay rate and lies outside this bound. No priority claim is made.

## 5. Evidence and responsibility

See the [rebuild instructions](README.md). The local audit used cached Mathlib with Lean 4.12.0. This mode does not check dependency Git revisions. The checks cover formal statements under their definitions and finite executable examples. Independent clean-machine replication is pending.

A human posed the stopping rule, synchronous arithmetic and equivalence questions. OpenAI Codex and AI agents contributed substantially to definitions, proof design, Lean code, examples, literature comparison, writing, simulated review and packaging. The AI review identified the reachability issue addressed in Section 2. Human expert validation of the specifications and references remains open. Please report counterexamples with input records, tick and observed frames.
