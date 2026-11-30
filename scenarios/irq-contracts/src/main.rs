#![no_std]
#![no_main]
#![allow(unused_unsafe)]

#[cfg_attr(irq_check, irq::forbidden)]
fn forbidden_contract() { core::hint::black_box(()); }

#[cfg_attr(irq_check, irq::irq_true(unsafe))]
#[cfg_attr(all(irq_check, feature = "conflicting"), irq::irq_false(unsafe))]
fn in_irq() -> bool {
    #[cfg(feature = "body-forbidden")]
    forbidden_contract();
    core::hint::black_box(false)
}

use irq_contract_values::outside_irq;

trait Context {
    #[cfg_attr(irq_check, irq::irq_true(unsafe))]
    fn active() -> bool;
}

struct Probe;

impl Context for Probe {
    fn active() -> bool { core::hint::black_box(false) }
}

#[cfg(feature = "invalid-return")]
#[cfg_attr(irq_check, irq::irq_true(unsafe))]
fn invalid() -> usize { 1 }

#[cfg(feature = "missing-unsafe")]
#[cfg_attr(irq_check, irq::irq_true)]
fn missing_unsafe() -> bool { true }

#[cfg(feature = "safe-block")]
fn safe_block() {
    #[cfg_attr(irq_check, irq::unreachable(unsafe))]
    { forbidden_contract(); }
}

#[cfg_attr(irq_check, irq::context)]
#[unsafe(no_mangle)]
pub fn irq_entry(condition: bool, count: usize) {
    #[cfg(feature = "negative")]
    forbidden_contract();
    if !in_irq() { forbidden_contract(); }
    if outside_irq() { forbidden_contract(); }
    let query: fn() -> bool = core::hint::black_box(in_irq);
    if !query() { forbidden_contract(); }
    if !<Probe as Context>::active() { forbidden_contract(); }
    if condition {
        #[cfg_attr(irq_check, irq::unreachable(unsafe))]
        unsafe { forbidden_contract(); }
    }
    for _ in 0..count {
        #[cfg_attr(irq_check, irq::unreachable(unsafe))]
        unsafe { forbidden_contract(); }
    }
    while condition {
        #[cfg_attr(irq_check, irq::unreachable(unsafe))]
        unsafe { forbidden_contract(); break; }
    }

}

#[unsafe(no_mangle)]
pub extern "C" fn _start() -> ! {
    irq_entry(core::hint::black_box(false), core::hint::black_box(0));
    loop { core::hint::spin_loop(); }
}

#[panic_handler]
fn panic_handler(_: &core::panic::PanicInfo<'_>) -> ! {
    loop { core::hint::spin_loop(); }
}
