(set-logic QF_UFBV)
; benchmark generated from python API
(set-info :status unknown)
(declare-fun code () (_ BitVec 32))
(assert
 (let ((?x147 (ite (and (bvsge code (_ bv4294967197 32)) (bvsle code (_ bv4294967295 32))) (_ bv1 64) (_ bv0 64))))
(let ((?x478 ((_ extract 31 31) code)))
(let ((?x1433 (concat ?x478 ?x478 ?x478 ?x478 ?x478 ?x478 ?x478 ?x478 ?x478 ?x478 ?x478 ?x478 ?x478 ?x478 ?x478 ?x478 ?x478 ?x478 ?x478 ?x478 ?x478 ?x478 ?x478 ?x478 ?x478 ?x478 ?x478 ?x478 ?x478 ?x478 ?x478 ?x478 code)))
(let ((?x4475 (concat (_ bv0 63) (ite (bvule (_ bv18446744073709551517 64) ?x1433) (_ bv1 1) (_ bv0 1)))))
(let (($x2100 (or (and true (and (distinct ?x4475 ?x147) true)))))
(let (($x160 (not (or true))))
(or $x160 $x2100))))))))
(check-sat)
